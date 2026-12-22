/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Etale.Pi
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.Smooth.Flat
public import TauCeti.Algebra.Matrix.Pi
import scripts.DocRoles

set_option doc.verso true

/-!
# Étale matrix splittings of algebras from finite étale covers

An Azumaya algebra $`R` over a commutative ring $`A` becomes a matrix algebra étale locally on
$`\operatorname{Spec} A` (Grothendieck, _Le groupe de Brauer I_, Théorème 5.1(ii)–(iii)). Étale
locally means on the charts $`\operatorname{Spec} B_i \to \operatorname{Spec} A` of an étale cover,
and since $`\operatorname{Spec} A` is quasi-compact finitely many charts suffice. This file passes
from such a finite cover to a single splitting algebra: the product $`B = \prod_i B_i` is étale over
$`A`, faithfully flat because the charts jointly cover $`\operatorname{Spec} A`, and splits $`R`
because each factor does.

## Main declarations

* {forward}`TauCeti.etale_matrix_splitting_of_finite_cover`: if finitely many étale $`A`-algebras
  $`B_i` have spectra jointly covering $`\operatorname{Spec} A` and each splits $`R` as
  $`n \times n` matrices, then $`\prod_i B_i` is étale and faithfully flat over $`A` and splits $`R`
  as $`n \times n` matrices.

The splitting hypothesis is all the proof uses, so the theorem is stated without an
{name (scope := "Mathlib.Algebra.Azumaya.Defs")}`IsAzumaya` hypothesis for $`R` over $`A`. For a
nonempty matrix index $`n`, an algebra with such a cover is Azumaya by descent, which is not
proved here; for empty $`n` the hypotheses only say that $`R` vanishes.

## References

* A. Grothendieck, _Le groupe de Brauer I : algèbres d'Azumaya et interprétations diverses_,
  Séminaire Bourbaki 290, 1964/65, Théorème 5.1, p. 210.
-/

public section

open scoped TensorProduct

namespace TauCeti

/-- *A finite étale cover splitting an algebra gives one étale, faithfully flat splitting algebra.*
If finitely many étale {lean}`A`-algebras $`B(i)` have spectra jointly covering
$`\operatorname{Spec} A` and each splits {lean}`R`, that is
{lean}`fun i => B i ⊗[A] R ≃ₐ[B i] Matrix n n (B i)`, then the product {lean}`∀ i, B i` is étale and
faithfully flat over {lean}`A` and splits {lean}`R` in the same way. This is the passage from an
affine étale cover to a single algebra in Grothendieck, _Le groupe de Brauer I_, Théorème 5.1. -/
theorem etale_matrix_splitting_of_finite_cover {A R ι : Type*} [CommRing A]
    [Semiring R] [Algebra A R] {n : Type*} [Fintype n] [Finite ι]
    {B : ι → Type*} [∀ i, CommRing (B i)] [∀ i, Algebra A (B i)] [∀ i, Algebra.Etale A (B i)]
    (hcover : ∀ p : PrimeSpectrum A, ∃ i, ∃ q : PrimeSpectrum (B i),
      q.asIdeal.comap (algebraMap A (B i)) = p.asIdeal)
    (hsplit : ∀ i, Nonempty (B i ⊗[A] R ≃ₐ[B i] Matrix n n (B i))) :
    Algebra.Etale A (∀ i, B i) ∧ Module.FaithfullyFlat A (∀ i, B i) ∧
      Nonempty ((∀ i, B i) ⊗[A] R ≃ₐ[∀ i, B i] Matrix n n (∀ i, B i)) := by
  classical
  have := Fintype.ofFinite ι
  refine ⟨inferInstance, .of_comap_surjective fun p ↦ ?_,
    ⟨piLeftMatrixEquiv fun i ↦ (hsplit i).some⟩⟩
  obtain ⟨i, q, hq⟩ := hcover p
  exact ⟨PrimeSpectrum.comap (Pi.evalRingHom B i) q, PrimeSpectrum.ext hq⟩

end TauCeti
