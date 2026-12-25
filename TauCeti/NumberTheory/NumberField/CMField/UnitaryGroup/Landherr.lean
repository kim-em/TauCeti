/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.NumberTheory.NumberField.CMField.IntegralAdeleNorm
import TauCeti.NumberTheory.NumberField.CMField.Landherr
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SignedSpace
import scripts.DocRoles

set_option doc.verso true

/-!
# Landherr's theorem for hermitian spaces with an adelic frame

Let $`E` be a CM field containing a primitive fourth and a primitive seventh root of unity. Two
hermitian spaces $`V = (J, x)` and $`W = (J', x')` over $`E` with adelic frames of the same signs
$`s` ({name}`TauCeti.FramedHermitianSpace`) are isometric over $`E`: there is
$`a \in \operatorname{GL}_n(E)` with $`a^* J a = J'`.

Comparing the frame of $`V` with that of {name}`TauCeti.FramedHermitianSpace.signed` gives an adelic
$`X` with $`X^*(J, X) = \operatorname{diag}(s)`, and Landherr's theorem in matrix form
({name}`NumberField.IsCMField.exists_conjTranspose_mul_mul_eq_diagonal`) gives a rational one.

This is the case of Landherr's theorem for CM fields with these roots of unity. Landherr's theorem
itself, the Hasse principle for hermitian spaces over a quadratic extension of number fields, has no
condition on roots of unity, and $`V` and $`W` are isometric at every place of the maximal real
subfield $`E^+`; so the conclusion holds over every CM field, which is not proved here. The roots of
unity enter the proof twice: they give the finite idele $`\nu` with
$`\operatorname{conj}(\nu) \cdot \nu = -1` from which {name}`TauCeti.FramedHermitianSpace.signed` is
built ({name}`NumberField.IsCMField.exists_star_mul_self_eq_neg_one`), and they make $`E / E^+`
unramified at every finite place
({name (scope := "TauCeti.NumberTheory.NumberField.CMField.Unramified")}`NumberField.IsCMField.isUnramifiedAt_of_isPrimitiveRoot`),
which the matrix form uses to find local norms.

## Main results

* {forward}`TauCeti.FramedHermitianSpace.exists_star_mul_gram_mul_eq`: *Landherr's theorem* for
  spaces with an adelic frame of the same signs, over a CM field containing a primitive fourth and a
  primitive seventh root of unity.

## Provenance

Adapted from the source's theorem New.Space.landherr in grh-lean
(https://github.com/lsernau/grh-lean at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], file
[grh/src/Lib/Adelic/Landherr.lean][Landherr], Apache 2.0, Copyright 2026 Anthropic, PBC). There the
field contains a primitive $`5040`-th root of unity.

## References

* W. Landherr, _Äquivalenz Hermitescher Formen über einem beliebigen algebraischen Zahlkörper_,
  Abh. Math. Sem. Univ. Hamburg 11 (1936), 245–248.
* M. Kirschmer, _Definite quadratic and hermitian forms with small class number_, Habilitation,
  RWTH Aachen University (2016), Theorem 2.4.1: hermitian spaces over a quadratic extension of a
  number field are isometric if and only if they are isometric at every place.

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[Landherr]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/Landherr.lean
-/

public section

open Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti.FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {s : ι → ℤˣ}

/-- For two spaces {lean}`V`, {lean}`W` with adelic frames of the same signs, $`x_V x_W^{-1}`,
written over $`\mathbb{A}_{\infty} \times \mathbb{A}_f`, carries the form of $`J_W` to that of
$`J_V`. -/
private theorem exists_conjTranspose_mul_gram_mul_eq (V W : FramedHermitianSpace E s) :
    ∃ X : Matrix ι ι (InfiniteAdeleRing E × 𝔸ᶠ[E]),
      Xᴴ * V.gram.map (algebraMap E _) * X = W.gram.map (algebraMap E _) := by
  let P₁ : Matrix ι ι (InfiniteAdeleRing E) := ↑(V.frame.1 * W.frame.1⁻¹)
  let P₂ : Matrix ι ι 𝔸ᶠ[E] := ↑(V.frame.2 * W.frame.2⁻¹)
  have h₁ : star P₁ * V.gram.map (algebraMap E _) * P₁ = W.gram.map (algebraMap E _) :=
    Units.star_mul_inv_mul_eq_of_star_mul_mul_eq V.star_mul_gram_mul_fst W.star_mul_gram_mul_fst
  have h₂ : star P₂ * V.gram.map (algebraMap E _) * P₂ = W.gram.map (algebraMap E _) :=
    Units.star_mul_inv_mul_eq_of_star_mul_mul_eq V.star_mul_gram_mul_snd W.star_mul_gram_mul_snd
  refine ⟨of fun i j ↦ (P₁ i j, P₂ i j), ?_⟩
  ext i j : 1
  refine Prod.ext ?_ ?_
  · simpa [Matrix.mul_apply, Prod.fst_sum, star_eq_conjTranspose] using congrFun₂ h₁ i j
  · simpa [Matrix.mul_apply, Prod.snd_sum, star_eq_conjTranspose] using congrFun₂ h₂ i j

/-- *Landherr's theorem for spaces with an adelic frame*, for CM fields with fourth and seventh
roots of unity. Let {lean}`E` be a CM field containing a primitive fourth and a primitive seventh
root of unity. Two hermitian spaces $`V = (J, x)` and $`W = (J', x')` over {lean}`E` with adelic
frames of the same signs {lean}`s` are isometric over {lean}`E`: there is
$`a \in \operatorname{GL}_n(E)` with $`a^* J a = J'`. Landherr's theorem gives the same conclusion
over every CM field, which is not proved here: the roots of unity are a hypothesis of this proof,
not of Landherr's theorem (see the module documentation). -/
theorem exists_star_mul_gram_mul_eq {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
    (h₇ : IsPrimitiveRoot ζ₇ 7) (V W : FramedHermitianSpace E s) :
    ∃ a : GL ι E, star (a : Matrix ι ι E) * V.gram * a = W.gram := by
  obtain ⟨ν, hν⟩ := IsCMField.exists_star_mul_self_eq_neg_one h₄ h₇
  let S := signed E _ (IsCMField.coe_star_mul_self_eq_neg_one hν) s
  -- The Gram matrix of every space is rationally equivalent to `diag(s)`.
  have h_diag (Y : FramedHermitianSpace E s) :
      ∃ a : GL ι E, star (a : Matrix ι ι E) * Y.gram * a = diagonal fun i ↦ ((s i : ℤ) : E) := by
    obtain ⟨X, hX⟩ := exists_conjTranspose_mul_gram_mul_eq Y S
    obtain ⟨A, hA⟩ := IsCMField.exists_conjTranspose_mul_mul_eq_diagonal h₄ h₇ s (X := X)
      (by simpa [S, diagonal_map] using hX)
    have hu : IsUnit (Aᴴ * Y.gram * A) := hA ▸ isUnit_diagonal_intCast_units s
    exact ⟨(isUnit_of_mul_isUnit_right hu).unit, hA⟩
  obtain ⟨a, ha⟩ := h_diag V
  obtain ⟨b, hb⟩ := h_diag W
  exact ⟨a * b⁻¹, Units.star_mul_inv_mul_eq_of_star_mul_mul_eq ha hb⟩

end TauCeti.FramedHermitianSpace
