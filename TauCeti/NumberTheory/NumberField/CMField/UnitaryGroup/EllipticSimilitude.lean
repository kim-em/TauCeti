/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.CMField
public import TauCeti.LinearAlgebra.Matrix.Hermitian.Similitude
public import TauCeti.NumberTheory.NumberField.CMType.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Matrix.Polynomial.Basic
import TauCeti.NumberTheory.NumberField.CMField.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Elliptic similitudes over a CM field

Let $`E` be a CM field with complex conjugation $`x \mapsto \operatorname{star}(x)`. For a square
matrix $`\beta` over $`E` and $`\nu \in \mathbb{Q}`, a matrix $`y` over $`E` is an *elliptic
similitude of $`\beta` with multiplier $`\nu`* ({forward}`Matrix.IsEllipticSimilitude`) if its
characteristic polynomial is irreducible over $`E`, $`\nu \ne 0`,
$`y^{H} \cdot \beta \cdot y = \nu \cdot \beta`, and every complex root $`r` of the characteristic
polynomial under every complex embedding of $`E` satisfies $`\operatorname{star}(r) \cdot r = \nu`,
that is $`|r|^2 = \nu`. These are the elements whose orbital integrals the comparison of traces
between unitary groups with different signs at the infinite places relates.

At each complex embedding $`\varphi`, a ring homomorphism from $`E` to $`\mathbb{C}`, the form
$`\beta` becomes diagonal in an eigenbasis of $`y`
({forward}`Matrix.IsEllipticSimilitude.exists_mul_eq_mul_diagonal`): the characteristic polynomial
of $`y` is separable, being irreducible in characteristic zero, so the complex eigenvalues of $`y`
are distinct, and the eigenvectors for two distinct eigenvalues are orthogonal for $`\beta` because
all the eigenvalues have absolute value $`\sqrt{\nu}`
({name}`Matrix.exists_mul_eq_mul_diagonal_and_conjTranspose_mul_mul_eq_diagonal`). In such a basis
the form $`\beta \cdot p(y)` is diagonal with entries $`b(i) \cdot p(d(i))`, where $`d` are the
eigenvalues and $`b` the diagonal of the form $`\beta`; so it is positive definite exactly when
every $`b(i) \cdot p(d(i))` is positive ({name}`Matrix.posDef_mul_aeval_iff`). Replacing $`\beta` by
$`\beta \cdot \delta(y)` for a polynomial $`\delta` over $`E` keeps $`y` an elliptic similitude with
the same multiplier ({forward}`Matrix.IsEllipticSimilitude.mul_aeval`), and multiplies these
diagonal entries by the $`\delta(d(i))`
({name}`Matrix.conjTranspose_mul_mul_aeval_mul_eq_diagonal`). When these entries are real, this
multiplies their signs; this is how the signs of a form at the infinite places are changed while the
elliptic similitude $`y` is kept.

The nonzero multiplier forces $`y` to be invertible ({forward}`Matrix.IsEllipticSimilitude.isUnit`).
The general matrix identities used here also apply to zero multipliers.

The roots of the characteristic polynomial under the conjugate embedding
$`\operatorname{star}(\varphi)` are the conjugates of those under $`\varphi`, so the root condition
only needs to be checked at the embeddings of a CM type
({forward}`Matrix.isEllipticSimilitude_iff_forall_mem_cmType`). The predicate is unchanged when
$`\beta` is replaced by $`\beta \cdot \delta(y)` for an invertible $`\delta(y)`
({forward}`Matrix.isEllipticSimilitude_mul_aeval_iff`), and when $`(y, \beta)` is replaced by
$`(P^{-1} \cdot y \cdot P, P^{H} \cdot \beta \cdot P)` for an invertible $`P`
({forward}`Matrix.isEllipticSimilitude_units_conj_iff`).

## Main definitions

* {forward_lean}`Matrix.IsEllipticSimilitude y β ν`: $`y` is an elliptic similitude of $`\beta`
  with multiplier $`\nu`.

## Main results

* {forward}`Matrix.IsEllipticSimilitude.separable_charpoly`: the characteristic polynomial is
  separable.
* {forward}`Matrix.IsEllipticSimilitude.isUnit`: the matrix is invertible.
* {forward}`Matrix.IsEllipticSimilitude.conjTranspose_map_mul_mul_map`: at every complex embedding
  $`y` is a similitude of $`\beta` with multiplier $`\nu`.
* {forward}`Matrix.IsEllipticSimilitude.exists_mul_eq_mul_diagonal`: at every complex embedding
  $`\beta` is diagonal in an eigenbasis of $`y`, whose eigenvalues have
  $`\operatorname{star}(d(i)) \cdot d(i) = \nu`.
* {forward}`Matrix.IsEllipticSimilitude.mul_aeval`: $`y` is an elliptic similitude of
  $`\beta \cdot \delta(y)`.
* {forward}`Matrix.isEllipticSimilitude_iff_forall_mem_cmType`: the root condition may be checked on
  a CM type.
* {forward}`Matrix.isEllipticSimilitude_mul_aeval_iff`: for invertible $`\delta(y)`, $`y` is an
  elliptic similitude of $`\beta \cdot \delta(y)` iff it is one of $`\beta`.
* {forward}`Matrix.isEllipticSimilitude_units_conj_iff`: invariance under a change of basis.

## Provenance

The definition and the diagonalisation at the infinite places follow the shorter formal proof of the
ShortGRH family, grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026
Anthropic, PBC),
[src/Lib/Adelic/TraceFormula/ChangingSigns.lean](https://github.com/lsernau/grh-lean/blob/main/src/Lib/Adelic/TraceFormula/ChangingSigns.lean)
(the source's definition of elliptic similitudes, the source's lemma on the diagonal form in an
eigenbasis, and the source's lemma on the change of form $`\beta \mapsto \beta \cdot \delta(y)`
realising prescribed signs); the formal proofs here are written independently.
-/

public section

open Polynomial NumberField NumberField.IsCMField

namespace Matrix

variable {E : Type*} [Field E] [CharZero E] [Algebra.IsIntegral ℚ E] [IsCMField E]
  {n : Type*} [Fintype n] [DecidableEq n]

/-- A matrix {lean}`y` over a CM field {lean}`E` is an *elliptic similitude of {lean}`β` with
multiplier {lean}`ν`* if its characteristic polynomial is irreducible, $`\nu \ne 0`,
{lean}`yᴴ * β * y = ν • β`, and every complex root $`r` of the characteristic polynomial under every
complex embedding of {lean}`E` satisfies $`\operatorname{star}(r) \cdot r = \nu`. Invertibility of
{lean}`y` follows from these conditions. -/
structure IsEllipticSimilitude (y β : Matrix n n E) (ν : ℚ) : Prop where
  /-- The multiplier is nonzero. -/
  multiplier_ne_zero : ν ≠ 0
  /-- The characteristic polynomial is irreducible. -/
  irreducible_charpoly : Irreducible y.charpoly
  /-- The similitude identity {lean}`yᴴ * β * y = ν • β`. -/
  conjTranspose_mul_mul : yᴴ * β * y = (ν : E) • β
  /-- Every complex root {lean}`r` of the characteristic polynomial has {lean}`star r * r = ν`. -/
  star_mul_self_of_mem_roots :
    ∀ φ : E →+* ℂ, ∀ r ∈ (y.charpoly.map φ).roots, star r * r = (ν : ℂ)

namespace IsEllipticSimilitude

variable {y β : Matrix n n E} {ν : ℚ}

/-- The characteristic polynomial of an elliptic similitude is separable. -/
theorem separable_charpoly (h : y.IsEllipticSimilitude β ν) : y.charpoly.Separable :=
  h.irreducible_charpoly.separable

/-- An elliptic similitude is invertible, since zero cannot be a complex eigenvalue when the
multiplier is nonzero. -/
theorem isUnit (h : y.IsEllipticSimilitude β ν) : IsUnit y := by
  let φ : E →+* ℂ := Classical.choice inferInstance
  rw [← spectrum.zero_notMem_iff E, mem_spectrum_iff_isRoot_charpoly]
  intro h0
  have hzero : (0 : ℂ) ∈ (y.charpoly.map φ).roots :=
    (mem_roots ((charpoly_monic y).map φ).ne_zero).2 (by simpa using h0.map (f := φ))
  exact h.multiplier_ne_zero (by simpa using (h.star_mul_self_of_mem_roots φ 0 hzero).symm)

/-- At every complex embedding {lean}`φ`, an elliptic similitude of {lean}`β` with multiplier
{lean}`ν` is a similitude of the complex form {lean}`β.map φ` with multiplier {lean}`ν`. -/
theorem conjTranspose_map_mul_mul_map (h : y.IsEllipticSimilitude β ν) (φ : E →+* ℂ) :
    (y.map φ)ᴴ * β.map φ * y.map φ = (ν : ℂ) • β.map φ := by
  -- a complex embedding of a CM field carries its conjugation to complex conjugation
  have hφ : Function.Semiconj φ star star := fun x ↦ by
    rw [star_eq_complexConj, complexEmbedding_complexConj, Complex.star_def]
  rw [← conjTranspose_map φ hφ, ← Matrix.map_mul, ← Matrix.map_mul,
    h.conjTranspose_mul_mul, map_smul' φ _ _ (map_mul φ), map_ratCast]

/-- *The form of an elliptic similitude is diagonal in an eigenbasis at each complex embedding.* For
every complex embedding {lean}`φ` there are an invertible complex matrix $`P` and $`d`, $`b` with
$`\varphi(y) \cdot P = P \cdot \operatorname{diagonal}(d)`,
$`P^{H} \cdot \varphi(\beta) \cdot P = \operatorname{diagonal}(b)`, and
$`\operatorname{star}(d(i)) \cdot d(i) = \nu` for all $`i`. -/
theorem exists_mul_eq_mul_diagonal (h : y.IsEllipticSimilitude β ν) (φ : E →+* ℂ) :
    ∃ (P : GL n ℂ) (d b : n → ℂ), y.map φ * P = P * diagonal d ∧
      (P : Matrix n n ℂ)ᴴ * β.map φ * P = diagonal b ∧ ∀ i, star (d i) * d i = ν := by
  have hc : (y.map φ).charpoly = y.charpoly.map φ := charpoly_map y φ
  refine exists_mul_eq_mul_diagonal_and_conjTranspose_mul_mul_eq_diagonal
    (h.conjTranspose_map_mul_mul_map φ) (IsAlgClosed.splits _) ?_ ?_
  · rw [hc]
    exact h.separable_charpoly.map
  · rw [hc]
    exact h.star_mul_self_of_mem_roots φ

/-- If {lean}`y` is an elliptic similitude of {lean}`β` with multiplier {lean}`ν`, then it is an
elliptic similitude of $`\beta \cdot \delta(y)` with multiplier {lean}`ν`, for every polynomial
{lean}`δ` over {lean}`E`. -/
theorem mul_aeval (h : y.IsEllipticSimilitude β ν) (δ : E[X]) :
    y.IsEllipticSimilitude (β * aeval y δ) ν where
  multiplier_ne_zero := h.multiplier_ne_zero
  irreducible_charpoly := h.irreducible_charpoly
  conjTranspose_mul_mul := conjTranspose_mul_mul_aeval_mul_eq_smul h.conjTranspose_mul_mul δ
  star_mul_self_of_mem_roots := h.star_mul_self_of_mem_roots

end IsEllipticSimilitude

variable {y β : Matrix n n E} {ν : ℚ}

/-- *The root condition can be checked on a CM type.* For a CM type {lean}`Φ` of {lean}`E`, the
matrix {lean}`y` is an elliptic similitude of {lean}`β` with multiplier {lean}`ν` if and only if the
other conditions hold and every complex root $`r` of the characteristic polynomial under every
embedding in {lean}`Φ` satisfies $`\operatorname{star}(r) \cdot r = \nu`: the roots under the
conjugate embedding $`\operatorname{star}(\varphi)` are the conjugates of those under $`\varphi`. -/
theorem isEllipticSimilitude_iff_forall_mem_cmType (Φ : TauCeti.CMType E) :
    y.IsEllipticSimilitude β ν ↔ ν ≠ 0 ∧ Irreducible y.charpoly ∧ yᴴ * β * y = (ν : E) • β ∧
      ∀ φ ∈ Φ, ∀ r ∈ (y.charpoly.map φ).roots, star r * r = (ν : ℂ) := by
  refine ⟨fun h ↦ ⟨h.multiplier_ne_zero, h.irreducible_charpoly, h.conjTranspose_mul_mul,
    fun φ _ ↦ h.star_mul_self_of_mem_roots φ⟩, fun ⟨hν, hirr, hβ, hΦ⟩ ↦ ⟨hν, hirr, hβ, ?_⟩⟩
  intro φ r hr
  by_cases hφ : φ ∈ Φ
  · exact hΦ φ hφ r hr
  -- `star r` is a root under the conjugate embedding `star φ`, which lies in `Φ`
  have hroot := ((mem_roots ((charpoly_monic y).map φ).ne_zero).1 hr).map (f := starRingEnd ℂ)
  rw [Polynomial.map_map, ← RingHom.star_def] at hroot
  have h := hΦ (star φ) ((Φ.star_mem_iff φ).2 hφ) (star r)
    ((mem_roots ((charpoly_monic y).map _).ne_zero).2 hroot)
  rwa [star_star, mul_comm] at h

/-- If $`\delta(y)` is invertible, then {lean}`y` is an elliptic similitude of
$`\beta \cdot \delta(y)` with multiplier {lean}`ν` if and only if it is an elliptic similitude of
{lean}`β` with multiplier {lean}`ν`. -/
theorem isEllipticSimilitude_mul_aeval_iff {δ : E[X]} (hδ : IsUnit (aeval y δ)) :
    y.IsEllipticSimilitude (β * aeval y δ) ν ↔ y.IsEllipticSimilitude β ν := by
  refine ⟨fun h ↦ ⟨h.multiplier_ne_zero, h.irreducible_charpoly, hδ.mul_left_injective ?_,
    h.star_mul_self_of_mem_roots⟩, fun h ↦ h.mul_aeval δ⟩
  calc yᴴ * β * y * aeval y δ = yᴴ * (β * aeval y δ) * y := by
        rw [Matrix.mul_assoc, ← aeval_mul_eq_mul_aeval rfl δ]
        simp only [Matrix.mul_assoc]
    _ = (ν : E) • (β * aeval y δ) := h.conjTranspose_mul_mul
    _ = (ν : E) • β * aeval y δ := (Matrix.smul_mul _ _ _).symm

/-- *Change of basis.* For an invertible {lean}`P`, the matrix $`P^{-1} \cdot y \cdot P` is an
elliptic similitude of $`P^{H} \cdot \beta \cdot P` with multiplier {lean}`ν` if and only if
{lean}`y` is an elliptic similitude of {lean}`β` with multiplier {lean}`ν`. -/
theorem isEllipticSimilitude_units_conj_iff (P : GL n E) :
    IsEllipticSimilitude ((P⁻¹ : GL n E) * y * P : Matrix n n E) ((P : Matrix n n E)ᴴ * β * P)
      ν ↔ y.IsEllipticSimilitude β ν := by
  have hc : ((P⁻¹ : GL n E) * y * P : Matrix n n E).charpoly = y.charpoly := by
    rw [coe_units_inv]
    exact charpoly_units_conj' P y
  have h1 : ((P⁻¹ : GL n E) : Matrix n n E)ᴴ * (P : Matrix n n E)ᴴ = 1 := by
    rw [← conjTranspose_mul, Units.mul_inv, conjTranspose_one]
  have hP : IsUnit (P : Matrix n n E)ᴴ := by
    simpa only [star_eq_conjTranspose] using (Units.isUnit P).star
  have hsim : ((P⁻¹ : GL n E) * y * P : Matrix n n E)ᴴ * ((P : Matrix n n E)ᴴ * β * P) *
      ((P⁻¹ : GL n E) * y * P) = (ν : E) • ((P : Matrix n n E)ᴴ * β * P) ↔
      yᴴ * β * y = (ν : E) • β := by
    have key : ((P⁻¹ : GL n E) * y * P : Matrix n n E)ᴴ * ((P : Matrix n n E)ᴴ * β * P) *
        ((P⁻¹ : GL n E) * y * P) = (P : Matrix n n E)ᴴ * (yᴴ * β * y) * P := by
      simp only [conjTranspose_mul, Matrix.mul_assoc, Units.mul_inv_cancel_left]
      rw [← Matrix.mul_assoc _ (P : Matrix n n E)ᴴ, h1, Matrix.one_mul]
    rw [key, ← Matrix.smul_mul, ← Matrix.mul_smul]
    exact ⟨fun h ↦ hP.mul_right_injective ((Units.isUnit P).mul_left_injective h),
      fun h ↦ by rw [h]⟩
  exact ⟨fun h ↦ ⟨h.multiplier_ne_zero, hc ▸ h.irreducible_charpoly,
      hsim.1 h.conjTranspose_mul_mul, hc ▸ h.star_mul_self_of_mem_roots⟩,
    fun h ↦ ⟨h.multiplier_ne_zero, hc ▸ h.irreducible_charpoly,
      hsim.2 h.conjTranspose_mul_mul, hc ▸ h.star_mul_self_of_mem_roots⟩⟩

end Matrix
