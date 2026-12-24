/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.RealAlgebraic.Projection.Delineability
import scripts.DocRoles

set_option doc.verso true

/-!
# The Collins projection of integer families

A finite family $`P` of polynomials with integer coefficients in the variables $`X 0, \ldots, X n`
enters cylindrical decomposition over $`\mathbb{R}` by mapping its coefficients to $`\mathbb{R}` and
singling out the distinguished variable $`X 0` with {name}`MvPolynomial.finSuccEquiv`. This gives
the real family {forward_lean}`Finset.integerFamily P` of polynomials in $`X 0` over
$`\mathbb{R}[X 1, \ldots, X n]`, whose fibers over a point $`x` of $`\mathbb{R}^n` are the
univariate polynomials $`t \mapsto f(\operatorname{Fin.cons}(t, x))`, $`f \in P`
({name}`MvPolynomial.polynomial_eval_map_finSuccEquiv`).

The Collins projection of this real family can be computed without leaving the integers: single out
$`X 0` over $`\mathbb{Z}` and project there. The result {forward}`Finset.integerProjection` of $`P`
is a finite family of integer polynomials in $`n` variables. The injective map
{lean}`Int.castRingHom ℝ` preserves the degrees of all reducta and of their derivatives, so the
principal subresultant coefficients are taken at the same formal bounds over $`\mathbb{Z}` and over
$`\mathbb{R}`, and the image of the integer projection is exactly the Collins projection of the real
family. Hence sign conditions on the integer projection delineate the real family.

## Main definitions

* {forward}`Finset.integerFamily`: the real family in the distinguished variable $`X 0` attached to
  a finite family of integer polynomials in $`n + 1` variables.
* {forward}`Finset.integerProjection`: its Collins projection, computed over $`\mathbb{Z}`.

## Main results

* {forward}`Finset.image_map_integerProjection`: the image of the integer projection in
  $`\mathbb{R}[X 1, \ldots, X n]` is the Collins projection of the real family.
* {forward}`TauCeti.nonempty_delineation_integerFamily_of_signInvariant_integerProjection`:
  *integer delineability*. If every element of the integer projection is sign-invariant on a
  preconnected set $`S \subseteq \mathbb{R}^n`, the real family has a delineation over $`S`.

## References

* G. E. Collins, *Quantifier elimination for real closed fields by cylindrical algebraic
  decomposition*, Lecture Notes in Computer Science 33 (1975), 134–183.
* S. Basu, R. Pollack, M.-F. Roy, _Algorithms in Real Algebraic Geometry_, second edition,
  Chapter 11.
-/

public section

open Polynomial

namespace Finset

variable {n : ℕ}

/-- The real family attached to a finite family {lean}`P` of integer polynomials in the variables
$`X 0, \ldots, X n`: map the coefficients to $`\mathbb{R}` and single out the distinguished variable
$`X 0`. -/
noncomputable def integerFamily (P : Finset (MvPolynomial (Fin (n + 1)) ℤ)) :
    Finset (MvPolynomial (Fin n) ℝ)[X] := by
  classical
  exact P.image fun f ↦ MvPolynomial.finSuccEquiv ℝ n (f.map (Int.castRingHom ℝ))

/-- The Collins projection of a finite family {lean}`P` of integer polynomials in the variables
$`X 0, \ldots, X n`, computed over $`\mathbb{Z}`: single out the distinguished variable $`X 0` and
take the Collins projection of the resulting family of polynomials in $`X 0` over
$`\mathbb{Z}[X 1, \ldots, X n]`. -/
noncomputable def integerProjection (P : Finset (MvPolynomial (Fin (n + 1)) ℤ)) :
    Finset (MvPolynomial (Fin n) ℤ) :=
  (P.image (MvPolynomial.finSuccEquiv ℤ n)).collinsProjection

/-- The members of the real family of {lean}`P` are the members of {lean}`P` mapped to
$`\mathbb{R}`, with the distinguished variable $`X 0` singled out. -/
@[simp]
theorem mem_integerFamily {P : Finset (MvPolynomial (Fin (n + 1)) ℤ)}
    {g : (MvPolynomial (Fin n) ℝ)[X]} :
    g ∈ P.integerFamily ↔
      ∃ f ∈ P, MvPolynomial.finSuccEquiv ℝ n (f.map (Int.castRingHom ℝ)) = g := by
  classical
  simp [integerFamily]

/-- The integer projection is the Collins projection of the family obtained by singling out the
distinguished variable $`X 0` over $`\mathbb{Z}`. -/
theorem integerProjection_def (P : Finset (MvPolynomial (Fin (n + 1)) ℤ)) :
    P.integerProjection = (P.image (MvPolynomial.finSuccEquiv ℤ n)).collinsProjection :=
  (rfl)

/-- The real family of the empty family is empty. -/
@[simp]
theorem integerFamily_empty : (∅ : Finset (MvPolynomial (Fin (n + 1)) ℤ)).integerFamily = ∅ := by
  ext
  simp

/-- The integer projection of the empty family is empty. -/
@[simp]
theorem integerProjection_empty :
    (∅ : Finset (MvPolynomial (Fin (n + 1)) ℤ)).integerProjection = ∅ := by
  simp [integerProjection_def]

/-- Enlarging a family of integer polynomials enlarges its real family. -/
@[gcongr]
theorem integerFamily_mono {P Q : Finset (MvPolynomial (Fin (n + 1)) ℤ)} (h : P ⊆ Q) :
    P.integerFamily ⊆ Q.integerFamily := by
  intro g hg
  obtain ⟨f, hf, rfl⟩ := mem_integerFamily.1 hg
  exact mem_integerFamily.2 ⟨f, h hf, rfl⟩

/-- Enlarging a family of integer polynomials enlarges its integer projection. -/
@[gcongr]
theorem integerProjection_mono {P Q : Finset (MvPolynomial (Fin (n + 1)) ℤ)} (h : P ⊆ Q) :
    P.integerProjection ⊆ Q.integerProjection :=
  collinsProjection_mono (image_subset_image h)

/-- *The integer projection computes the real projection.* Mapping the integer projection of
{lean}`P` to $`\mathbb{R}` gives the Collins projection of the real family of {lean}`P`. -/
theorem image_map_integerProjection [DecidableEq (MvPolynomial (Fin n) ℝ)]
    (P : Finset (MvPolynomial (Fin (n + 1)) ℤ)) :
    P.integerProjection.image (MvPolynomial.map (Int.castRingHom ℝ)) =
      P.integerFamily.collinsProjection := by
  classical
  -- `collinsProjection_image_finSuccEquiv_map` is stated with arbitrary `DecidableEq` instances;
  -- `convert` identifies them with the ones here, leaving the two descriptions of the family.
  convert (collinsProjection_image_finSuccEquiv_map (RingHom.injective_int (Int.castRingHom ℝ))
    P).symm using 2
  · exact integerProjection_def P
  · ext
    simp

end Finset

namespace TauCeti

variable {n : ℕ} {S : Set (Fin n → ℝ)}

/-- *Integer delineability.* Let {lean}`P` be a finite family of polynomials with integer
coefficients in the variables $`X 0, \ldots, X n`. If every element of its integer projection is
sign-invariant on a preconnected set $`S \subseteq \mathbb{R}^n`, then the real family of {lean}`P`
has a delineation over {lean}`S`: its fibers over $`x \in S` are the polynomials
$`t \mapsto f(\operatorname{Fin.cons}(t, x))`, $`f \in P`. -/
theorem nonempty_delineation_integerFamily_of_signInvariant_integerProjection
    {P : Finset (MvPolynomial (Fin (n + 1)) ℤ)} (hS : IsPreconnected S)
    (h : ∀ q ∈ P.integerProjection,
      SignInvariant (fun x ↦ MvPolynomial.eval₂ (Int.castRingHom ℝ) x q) S) :
    Nonempty (Delineation fun (p : P.integerFamily) (x : S) ↦
      p.val.map (MvPolynomial.eval₂Hom (RingHom.id ℝ) x.val)) := by
  classical
  exact nonempty_delineation_image_finSuccEquiv_map_of_signInvariant_collinsProjection hS h

end TauCeti
