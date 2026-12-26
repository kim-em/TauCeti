/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DeRham.Differential
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Homology.HomologicalComplex
import scripts.DocRoles

set_option doc.verso true

/-!
# The ordinary algebraic de Rham complex

For an $`A`-algebra $`B`, the algebraic de Rham complex $`\Omega^\bullet_{B/A}` is the cochain
complex of $`A`-modules, indexed by $`\mathbb{N}`, whose degree-$`n` object is the module of
differential forms $`\Omega^n = \bigwedge^n_B \Omega_{B/A}` and whose differential is the de Rham
differential {name}`TauCeti.DeRham.d`. Its objects are $`B`-modules, but it is a complex of
$`A`-modules only: the differential is not $`B`-linear.

## Main definitions

* {forward}`TauCeti.DeRham.complex` applied to $`A` and $`B`: the de Rham complex, a
  {name}`CochainComplex` in {name}`ModuleCat` $`A`, indexed by {lean}`ℕ`.

## Main results

* {forward}`TauCeti.DeRham.complex_X`: its degree-$`n` object is {name}`TauCeti.DeRham.Forms`
  applied to $`A`, $`B` and $`n`.
* {forward}`TauCeti.DeRham.complex_d`: its differential from degree $`n` to $`n + 1` is
  {name}`TauCeti.DeRham.d` applied to $`A`, $`B` and $`n`.

## Implementation notes

The body of {forward (full := TauCeti.DeRham.complex)}`complex` is exposed: the degree-$`n` object
is the module of forms only definitionally, and the statement of
{forward (full := TauCeti.DeRham.complex_d)}`complex_d` relies on this.

## References

* The Stacks Project, Section 10.132 (Tag 0FKF).
-/

universe u

namespace TauCeti.DeRham

open CategoryTheory

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]

public section

/-- *The ordinary algebraic de Rham complex* $`\Omega^\bullet_{B/A}`: the cochain complex of
{lean}`A`-modules $`\Omega^0 \to \Omega^1 \to \Omega^2 \to \cdots` of differential forms
$`\Omega^n = \bigwedge^n_B \Omega_{B/A}`, with the de Rham differential. -/
@[expose]
noncomputable def complex : CochainComplex (ModuleCat.{u} A) ℕ :=
  CochainComplex.of (fun n => ModuleCat.of A (Forms A B n)) (fun n => ModuleCat.ofHom (d A B n))
    fun n => by
      ext ω
      simp

/-- The degree-{lean}`n` object of the de Rham complex is the module of differential
{lean}`n`-forms. -/
theorem complex_X (n : ℕ) : (complex A B).X n = ModuleCat.of A (Forms A B n) :=
  rfl

/-- The differential of the de Rham complex from degree {lean}`n` to degree $`n + 1` is
{lean}`d A B n`. -/
@[simp]
theorem complex_d (n : ℕ) : (complex A B).d n (n + 1) = ModuleCat.ofHom (d A B n) := by
  simp only [complex, CochainComplex.of_d]

end

end TauCeti.DeRham
