/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Compact.Character.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The orthonormal systems cut out by Schur orthogonality

Fix an algebraically closed field $`\mathbb{k}` ({name}`RCLike`, so $`\mathbb{C}`) and a family
$`\pi i` of pairwise inequivalent finite-dimensional irreducible representations of a compact group
$`G`, one for each index $`i`. This file assembles the two orthogonality relations of
{module}`TauCeti.RepresentationTheory.Compact.SchurOrthogonality` and
{module}`TauCeti.RepresentationTheory.Compact.Character.Basic` into {name}`Orthonormal` families in
$`L^2(G)`:

* the *normalized matrix coefficients* $`\sqrt{\dim V_i} \cdot (\pi i)_{ab}`, indexed by
  $`\Sigma_i \operatorname{Fin}(\dim V_i) \times \operatorname{Fin}(\dim V_i)`;
* the *characters* $`\chi_{\pi i}`, indexed by $`i`.

The family is arbitrary apart from being pairwise inequivalent, so the first is a subsystem of the
system that the Peter-Weyl theorem proves complete: it is the whole of it only when the family runs
over one representative of every irreducible equivalence class. The second lies in the central
subspace of $`L^2(G)`.

## Main statements

* {forward}`TauCeti.ContRepresentation.orthonormal_matrixCoeffLp`: the normalized matrix
  coefficients of a family of pairwise inequivalent irreducible unitary representations on inner
  product spaces, with chosen orthonormal bases, form an orthonormal system in $`L^2(G)`.
* {forward}`ContRepresentation.orthonormal_characterLp`: the characters of a family of pairwise
  inequivalent irreducible representations on normed spaces form an orthonormal system in $`L^2(G)`;
  neither unitarity, inner products nor bases are needed.

## Implementation notes

Inequivalence is the hypothesis that for all $`i \ne j` there is no
{name}`ContRepresentation.Equiv` from $`\pi i` to $`\pi j` ({name}`Pairwise`, {name}`IsEmpty`).
Nothing here selects the family: "one representative per equivalence class" is chosen data, supplied
by the caller as $`\pi` (together with the orthonormal bases $`e` for the matrix coefficients,
exactly as the Peter-Weyl basis uses it).

Both systems live in the _same_ $`L^2(G)`, so the index of the matrix-coefficient system is a sigma
type over the family rather than a product: different $`i` contribute different numbers of
coefficients.

The normalizing scalar is $`\sqrt{n i}`, where $`n(i)` is the cardinality of the index type of the
chosen basis of $`V(i)` and so equals $`\operatorname{finrank}_{\mathbb{k}} V(i)` by
{name}`Module.finrank_eq_card_basis`. Taking the basis index as data rather than reading it off
{name}`Module.finrank` is what lets the caller keep whatever indexing the representation came with.

The completeness of the first system is proved in
{module -checked}`TauCeti.RepresentationTheory.Compact.PeterWeyl` for a family that also exhausts
the irreducibles; the completeness of the second (class-function completeness) is proved in
{module -checked}`TauCeti.RepresentationTheory.Compact.Character.Basis`. The mathematical
development follows Daniel Bump, _Lie Groups_, second edition, Chapter 2.
-/

public section

open _root_.ContRepresentation

open MeasureTheory
open scoped InnerProductSpace

namespace TauCeti

namespace ContRepresentation

section OrthonormalSystem

variable {𝕜 G ι : Type*} {V : ι → Type*} [RCLike 𝕜] [IsAlgClosed 𝕜]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
  [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace 𝕜 (V i)]
  [∀ i, NormedSpace ℝ (V i)] [∀ i, SMulCommClass ℝ 𝕜 (V i)]
  [∀ i, FiniteDimensional 𝕜 (V i)]

local instance instCompleteSpaceOrthonormalSystem (i : ι) : CompleteSpace (V i) :=
  FiniteDimensional.completeSpace 𝕜 (V i)

variable (π : ∀ i, ContRepresentation 𝕜 G (V i)) (hπ : ∀ i, Continuous (π i))

/-- *The normalized matrix coefficients are orthonormal.* For a family {lean}`π` of pairwise
inequivalent finite-dimensional irreducible unitary representations of a compact group, with a
chosen orthonormal basis $`e(i)` of each carrier, the functions
$`\sqrt{\dim V_i} \bullet \langle \pi(i)(\cdot)(e(i)(a)), e(i)(b) \rangle` form an orthonormal
system in $`L^2(G)` indexed by {lean}`Σ i, Fin (n i) × Fin (n i)`.

Within a single $`i` this is the first Schur orthogonality relation, whose value $`(n i)^{-1}` on
the diagonal is exactly what the normalization $`\sqrt{n i}` cancels; across distinct $`i` it is the
second relation, whose hypothesis Schur's lemma supplies from inequivalence.

The family is not asked to be exhaustive, so this is in general a subsystem of the system that the
Peter-Weyl theorem completes to a Hilbert basis of $`L^2(G)`; it is that whole system exactly when
{lean}`π` contains a representative of every irreducible equivalence class. -/
theorem orthonormal_matrixCoeffLp {n : ι → ℕ} (hunitary : ∀ i, IsUnitary (π i))
    (hirr : ∀ i, Representation.IsIrreducible (π i).toRepresentation)
    (hne : Pairwise fun i j ↦ IsEmpty (_root_.ContRepresentation.Equiv (π i) (π j)))
    (e : ∀ i, OrthonormalBasis (Fin (n i)) 𝕜 (V i)) :
    Orthonormal 𝕜 fun x : Σ i, Fin (n i) × Fin (n i) ↦
      (Real.sqrt (n x.1) : 𝕜) •
        matrixCoeffLp (π x.1) (hπ x.1) (e x.1 x.2.1) (e x.1 x.2.2) := by
  classical
  rw [orthonormal_iff_ite]
  rintro ⟨i, a, b⟩ ⟨j, c, d⟩
  rw [inner_smul_left, inner_smul_right, RCLike.conj_ofReal]
  rcases eq_or_ne i j with rfl | hij
  · -- `Fin (n i)` is inhabited by `a`, so the dimension is positive and the normalization is legal.
    have hn : (0 : ℝ) < n i := by
      exact_mod_cast Fin.pos a
    have hsq : (Real.sqrt (n i) : 𝕜) * (Real.sqrt (n i) : 𝕜) = (n i : 𝕜) := by
      rw [← RCLike.ofReal_mul, Real.mul_self_sqrt hn.le, RCLike.ofReal_natCast]
    rw [(π i).schur_orthogonality_basis (hπ i) (hunitary i) (hirr i) (e i) b a d c,
      ← mul_assoc, ← mul_assoc, hsq]
    have hn' : (n i : 𝕜) ≠ 0 := by
      exact_mod_cast hn.ne'
    split_ifs <;> simp_all [Sigma.ext_iff, Prod.ext_iff]
  · rw [(π i).schur_orthogonality (hπ i) (π j) (hπ j) (hunitary j) (hirr i) (hirr j) (hne hij)]
    simp [Sigma.ext_iff, hij]

end OrthonormalSystem

section CharacterSystem

variable {𝕜 G ι : Type*} {V : ι → Type*} [RCLike 𝕜] [IsAlgClosed 𝕜]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
  [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace 𝕜 (V i)] [∀ i, FiniteDimensional 𝕜 (V i)]

variable (π : ∀ i, ContRepresentation 𝕜 G (V i)) (hπ : ∀ i, Continuous (π i))

/-- *The irreducible characters are orthonormal.* Over an algebraically closed field, the
characters of a family of pairwise inequivalent finite-dimensional irreducible representations of a
compact group form an orthonormal system in $`L^2(G)`.

This is the system form of the two character orthogonality relations: normalization is the first,
and orthogonality across the family is the second, whose intertwiner hypothesis Schur's lemma
supplies from inequivalence. For a finite group it is the statement that the irreducible characters
are an orthonormal set of class functions. -/
theorem _root_.ContRepresentation.orthonormal_characterLp
    (hirr : ∀ i, Representation.IsIrreducible (π i).toRepresentation)
    (hne : Pairwise fun i j ↦ IsEmpty (_root_.ContRepresentation.Equiv (π i) (π j))) :
    Orthonormal 𝕜 fun i ↦ characterLp (π i) (hπ i) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  rcases eq_or_ne i j with rfl | hij
  · simpa using character_orthonormal_self (π i) (hπ i) (hirr i)
  · -- The second character orthogonality asks for the intertwiners `π j → π i`, not `π i → π j`,
    -- so it is the pair `(j, i)` that Schur's lemma is applied to.
    rw [character_orthonormal_distinct (π i) (hπ i) (π j) (hπ j)
      fun f ↦ by
        simp [ContRepresentation.eq_zero_of_isEmpty_equiv (hirr j) (hirr i) (hne hij.symm) f]]
    simp [hij]

end CharacterSystem

end ContRepresentation

end TauCeti
