/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Central.Matrix
public import Mathlib.Algebra.Central.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.LittleWedderburn
public import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import scripts.DocRoles

set_option doc.verso true

/-!
# Wedderburn-Artin for central simple algebras

Mathlib's {name}`IsSimpleRing.exists_algEquiv_matrix_divisionRing_finite` writes a
finite-dimensional simple $`K`-algebra $`A` as a matrix algebra
{forward_lean}`Matrix (Fin n) (Fin n) D` over a division algebra $`D`, but it says nothing about the
centre of $`D`: the theorem is about simplicity alone. For the theory of central simple algebras one
needs the refinement in which $`D` is again *central* over $`K`, because that is the hypothesis
every later structure theorem (the degree, Skolem-Noether, the Brauer group) carries.

This file supplies the missing step. Feeding Mathlib's Wedderburn-Artin theorem the centrality
descent {name}`Algebra.IsCentral.of_matrix` gives a $`K`-algebra isomorphism
$`A \simeq_{a} \operatorname{Matrix}(\operatorname{Fin}(n), \operatorname{Fin}(n), D)` with $`D` a
central division algebra, together with the dimension count
$`\operatorname{finrank}(K, A) = n^2 \cdot \operatorname{finrank}(K, D)`.

The same file settles the finite base field. A finite division ring is a field (little Wedderburn),
so {name}`Algebra.IsCentral.baseField_essentially_unique` collapses a finite central division
algebra to its base field, and every central simple algebra over a finite field is a full matrix
algebra {forward_lean}`Matrix (Fin n) (Fin n) K`. In particular its dimension is the square $`n^2`.
Centrality is what makes this work: $`\mathbb{F}_{q^m}` is a finite division algebra over
$`\mathbb{F}_q` which is _not_ the base field, the failure being exactly that its structure map is
not surjective.

## Main results

* {forward}`IsSimpleRing.exists_algEquiv_matrix_centralDivisionRing`: *Wedderburn-Artin for central
  simple algebras*. A finite-dimensional central simple $`K`-algebra $`A` is
  {forward_lean}`Matrix (Fin n) (Fin n) D` for a finite-dimensional *central* division $`K`-algebra
  $`D`, and $`\operatorname{finrank}(K, A) = n^2 \cdot \operatorname{finrank}(K, D)`.
* {forward}`IsSimpleRing.exists_algEquiv_matrix_of_forall_nonempty_algEquiv`: over a field whose
  finite-dimensional central division algebras are all the field itself, every finite-dimensional
  central simple algebra is a full matrix algebra over that field. It is the criterion behind
  {forward}`IsSimpleRing.exists_algEquiv_matrix_of_finite` below and
  {name (scope := "TauCeti.Algebra.CentralSimple.SeparablyClosed")}`IsSimpleRing.exists_algEquiv_matrix_of_isSepClosed`
  in {module -checked}`TauCeti.Algebra.CentralSimple.SeparablyClosed`.
* {forward}`TauCeti.baseFieldAlgEquivOfFinite`: a finite central division algebra over a field is
  the base field.
* {forward}`IsSimpleRing.exists_algEquiv_matrix_of_finite`: a central simple algebra over a *finite*
  field is a full matrix algebra over that field, so in particular its dimension is the perfect
  square $`n^2`. That dimension count holds over every base field, by
  {name (scope := "TauCeti.Algebra.CentralSimple.Degree")}`IsSimpleRing.isSquare_finrank` in
  {module -checked}`TauCeti.Algebra.CentralSimple.Degree`, which is the statement to use; only the
  matrix presentation itself is special to a finite field.

## Implementation notes

{forward}`TauCeti.baseFieldAlgEquivOfFinite` assumes {forward_lean}`Finite D`, the single hypothesis
little Wedderburn needs, rather than the pair {forward_lean}`Finite K` and
$`\operatorname{FiniteDimensional}(K, D)`; the two are equivalent, because $`K` embeds in $`D`. The
central-simple corollary does take the pair {forward_lean}`Finite K` and
$`\operatorname{FiniteDimensional}(K, A)`, which is how a finite base field is met in practice.

Uniqueness of the pair $`(n, D)` is _not_ proved here; it needs the invariance of the Wedderburn
data, which is a separate development.

## References

See R. S. Pierce, _Associative Algebras_, GTM 88, Chapter 12, and P. Gille, T. Szamuely, *Central
Simple Algebras and Galois Cohomology*, Chapter 2.
-/

public section

universe u

/-! ### Wedderburn-Artin for central simple algebras -/

namespace IsSimpleRing

variable (K : Type*) [Field K] (A : Type u) [Ring A] [Algebra K A]

/-- *Wedderburn-Artin for central simple algebras.* A finite-dimensional central simple
{lean}`K`-algebra {lean}`A` is isomorphic to a matrix algebra over a finite-dimensional *central*
division {lean}`K`-algebra $`D`, and then
$`\operatorname{finrank}(K, A) = n^2 \cdot \operatorname{finrank}(K, D)`.

Mathlib's {name}`IsSimpleRing.exists_algEquiv_matrix_divisionRing_finite` supplies everything except
the centrality of $`D`, which comes from {name}`Algebra.IsCentral.of_matrix`. -/
theorem exists_algEquiv_matrix_centralDivisionRing [Algebra.IsCentral K A] [IsSimpleRing A]
    [FiniteDimensional K A] :
    ∃ (n : ℕ) (_ : NeZero n) (D : Type u) (_ : DivisionRing D) (_ : Algebra K D)
      (_ : Algebra.IsCentral K D) (_ : FiniteDimensional K D),
      Module.finrank K A = n ^ 2 * Module.finrank K D ∧
        Nonempty (A ≃ₐ[K] Matrix (Fin n) (Fin n) D) := by
  have := IsArtinianRing.of_finite K A
  obtain ⟨n, hn, D, hD, hDalg, hDfin, ⟨e⟩⟩ :=
    exists_algEquiv_matrix_divisionRing_finite K A
  have : Nonempty (Fin n) := ⟨0⟩
  have : Algebra.IsCentral K (Matrix (Fin n) (Fin n) D) :=
    Algebra.IsCentral.of_algEquiv K A _ e
  refine ⟨n, hn, D, hD, hDalg, Algebra.IsCentral.of_matrix K D (Fin n), hDfin, ?_, ⟨e⟩⟩
  rw [e.toLinearEquiv.finrank_eq, Module.finrank_matrix, Fintype.card_fin]
  ring

/-- *A field whose central division algebras are all itself splits every central simple algebra.*
Given the Wedderburn presentation $`A \simeq_{a} M_n(D)`, the hypothesis collapses $`D` to
{lean}`K`.

The hypothesis says that {lean}`K` admits no finite-dimensional central division algebra other than
itself, equivalently that its Brauer group is trivial. It holds over a finite field, by little
Wedderburn, and over a separably closed field, where Jacobson--Noether would otherwise produce a
separable element outside the base field. -/
theorem exists_algEquiv_matrix_of_forall_nonempty_algEquiv [Algebra.IsCentral K A]
    [IsSimpleRing A] [FiniteDimensional K A]
    (h : ∀ (D : Type u) [DivisionRing D] [Algebra K D] [Algebra.IsCentral K D]
      [FiniteDimensional K D], Nonempty (D ≃ₐ[K] K)) :
    ∃ (n : ℕ) (_ : NeZero n), Module.finrank K A = n ^ 2 ∧
      Nonempty (A ≃ₐ[K] Matrix (Fin n) (Fin n) K) := by
  obtain ⟨n, hn, D, _, _, _, _, hrank, ⟨e⟩⟩ := exists_algEquiv_matrix_centralDivisionRing K A
  obtain ⟨d⟩ := h D
  refine ⟨n, hn, ?_, ⟨e.trans (AlgEquiv.mapMatrix d)⟩⟩
  rw [hrank, d.toLinearEquiv.finrank_eq, Module.finrank_self, mul_one]

end IsSimpleRing

namespace TauCeti

/-! ### Finite central division algebras and finite base fields -/

section Finite

variable (K : Type*) [Field K] (D : Type*) [DivisionRing D] [Algebra K D]
  [Algebra.IsCentral K D] [Finite D]

/-- A *finite central division algebra over a field is the base field*, as an isomorphism of
{lean}`K`-algebras.

A finite division ring is a field by little Wedderburn (the instance {name}`littleWedderburn`), so
$`K \to D` is a central extension of fields and
{name}`Algebra.IsCentral.baseField_essentially_unique` applied to the tower $`D / D / K` makes it
bijective. Centrality is essential: $`\mathbb{F}_{q^m}` is a finite division algebra over
$`\mathbb{F}_q` whose structure map is not surjective for $`m > 1`. -/
noncomputable def baseFieldAlgEquivOfFinite : D ≃ₐ[K] K :=
  (AlgEquiv.ofBijective (Algebra.ofId K D)
    (Algebra.IsCentral.baseField_essentially_unique K D D)).symm

@[simp]
theorem baseFieldAlgEquivOfFinite_symm_apply (a : K) :
    (baseFieldAlgEquivOfFinite K D).symm a = algebraMap K D a := by
  rfl

@[simp]
theorem algebraMap_baseFieldAlgEquivOfFinite (x : D) :
    algebraMap K D (baseFieldAlgEquivOfFinite K D x) = x := by
  rw [← baseFieldAlgEquivOfFinite_symm_apply, AlgEquiv.symm_apply_apply]

/-- A finite central division algebra over a field is one-dimensional over it. -/
theorem finrank_eq_one_of_finite : Module.finrank K D = 1 := by
  rw [(baseFieldAlgEquivOfFinite K D).toLinearEquiv.finrank_eq, Module.finrank_self]

end Finite

end TauCeti

namespace IsSimpleRing

variable (K : Type*) [Field K] [Finite K] (A : Type u) [Ring A] [Algebra K A]
  [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A]

/-- *A central simple algebra over a finite field is a full matrix algebra.* Over a finite field
the only finite-dimensional central division algebra is the field itself, so the division algebra in
the Wedderburn presentation collapses and $`\operatorname{finrank}(K, A) = n^2`.

This is the finite-field analogue of Mathlib's
{name (scope := "Mathlib.RingTheory.SimpleModule.IsAlgClosed")}`IsSimpleRing.exists_algEquiv_matrix_of_isAlgClosed`;
note that {lean}`IsSimpleRing A` alone would not suffice, since {lean}`A` could be a proper field
extension of {lean}`K`. -/
theorem exists_algEquiv_matrix_of_finite :
    ∃ (n : ℕ) (_ : NeZero n), Module.finrank K A = n ^ 2 ∧
      Nonempty (A ≃ₐ[K] Matrix (Fin n) (Fin n) K) :=
  exists_algEquiv_matrix_of_forall_nonempty_algEquiv K A fun D ↦
    have : Finite D := Module.finite_of_finite K
    ⟨TauCeti.baseFieldAlgEquivOfFinite K D⟩

end IsSimpleRing
