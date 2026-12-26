/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Compact.SchurOrthogonality
public import TauCeti.RepresentationTheory.Continuous.Character
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Compact.UnitaryModel
import scripts.DocRoles

set_option doc.verso true

/-!
# Orthonormality of the characters of a compact group

The character of a finite-dimensional continuous representation of a compact group is a continuous
function, hence square integrable for normalized Haar measure. This file records its image in
$`L^2(G)` and proves the two orthogonality relations that make the irreducible characters an
orthonormal system: the normalization $`\int |\chi_\pi|^2 = 1` for an irreducible $`\pi` over an
algebraically closed scalar field, and the orthogonality
$`\int \overline{\chi_\pi} \cdot \chi_\rho = 0` for a pair $`\pi`, $`\rho` admitting no nonzero
continuous intertwiner $`\rho \to \pi`. Neither statement asks $`\pi` to be unitary or its carrier
to be an inner product space. Schur's lemma is what supplies that hypothesis for a pair of
inequivalent irreducibles; deriving it is not done here.

Both statements are read off the Schur orthogonality relations of
{module}`TauCeti.RepresentationTheory.Compact.SchurOrthogonality` and
{module}`TauCeti.RepresentationTheory.Compact.Intertwiner.Basic`: a character is, up to conjugation,
the sum of the diagonal matrix coefficients in an orthonormal basis, so an inner product of
characters is a double sum of inner products of matrix coefficients. The {forward_lean}`[Finite G]`
shadow of these two results is Mathlib's {name}`Representation.char_orthonormal`, whose finite
average is replaced here by the Haar integral.

## Main definitions

* {forward}`ContRepresentation.characterLp`: the character as an element of
  $`\operatorname{Lp}(𝕜, 2, \operatorname{haarProb}(G))`.

## Main statements

* {forward}`ContRepresentation.inner_characterLp_eq_sum`: the $`L^2` inner product of two characters
  is the double sum of the inner products of the diagonal matrix coefficients.
* {forward}`ContRepresentation.character_orthonormal_self`: *first character orthogonality.* Over an
  algebraically closed $`\mathbb{k}`, the character of a finite-dimensional irreducible
  representation is a unit vector of $`L^2(G)`; neither unitarity nor an inner product on the
  carrier is assumed.
* {forward}`ContRepresentation.character_orthonormal_distinct`: *second character orthogonality.*
  The characters of two representations with no nonzero intertwiner $`\rho \to \pi` are
  $`L^2`-orthogonal; again neither unitarity nor an inner product is assumed.

## Implementation notes

The diagonal matrix coefficient $`\operatorname{matrixCoeff}(\pi, h_\pi, e_i, e_i)` is
$`g \mapsto \langle \pi(g)(e_i), e_i \rangle`, while the diagonal entry of the matrix of $`\pi g`
that the trace sums is $`\langle e_i, \pi(g)(e_i) \rangle`; in Mathlib's convention, where the inner
product is conjugate linear in its first argument, these are conjugate to one another. So a
character is the conjugate, not the sum, of its diagonal matrix coefficients
({name}`ContRepresentation.star_character`), and
{forward (full := ContRepresentation.inner_characterLp_eq_sum)}`inner_characterLp_eq_sum` carries
that conjugation as a transposition of the two arguments of the inner product. That transposition is
also why
{forward (full := ContRepresentation.character_orthonormal_distinct)}`character_orthonormal_distinct`
asks for the vanishing of the intertwiners $`\rho \to \pi` rather than $`\pi \to \rho`: those are
exactly the hypotheses of {name}`ContRepresentation.schur_orthogonality_distinct` at the transposed
pair. The reverse orientation is the conjugate statement, since
$`\langle \chi_\pi, \chi_\rho \rangle = \overline{\langle \chi_\rho, \chi_\pi \rangle}`.

Packaging the character in $`L^2` asks nothing of $`V` beyond the finite-dimensional normed
structure that the character itself needs, so
{forward (full := ContRepresentation.characterLp)}`characterLp` is stated there; $`V` carries an
inner product only in
{forward (full := ContRepresentation.inner_characterLp_eq_sum)}`inner_characterLp_eq_sum`, where an
orthonormal basis enters, and in the unitary form of the second relation that is the private step of
{forward (full := ContRepresentation.character_orthonormal_distinct)}`character_orthonormal_distinct`.
The scalars stay {name}`RCLike` even for that packaging: {name}`ContinuousMap.toLp` needs
{name}`SecondCountableTopologyEither` for $`G` and $`𝕜`, which a general complete nontrivially
normed field does not supply.

Both orthogonality relations are stated for normed carriers. The character does not change under
conjugation ({name}`ContinuousLinearEquiv.character_congr`), so it is computed on a unitary
conjugate of $`\pi` on the standard model
$`\operatorname{EuclideanSpace}(𝕜, \operatorname{Fin}(\dim V))`
({name}`ContRepresentation.exists_isUnitary_congr_euclideanSpace`), and the intertwiners are
transported along the conjugations.

Class-function completeness is proved using Peter-Weyl in
{module -checked}`TauCeti.RepresentationTheory.Compact.Character.Basis`. The mathematical
development follows Daniel Bump, _Lie Groups_, second edition, Chapter 2.
-/

public section

open MeasureTheory
open scoped InnerProductSpace

open TauCeti

namespace ContRepresentation

section CharacterLp

variable {𝕜 G V : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [FiniteDimensional 𝕜 V]

/-- The character of a finite-dimensional continuous representation as an element of $`L^2(G)` for
normalized Haar measure.

The character is continuous and {lean}`G` is compact, so {name}`ContinuousMap.toLp` applies; the
normalization of Haar measure to a probability measure is what makes {lean}`‖characterLp π hπ‖ = 1`
the right form of orthonormality. -/
noncomputable def characterLp (π : ContRepresentation 𝕜 G V) (hπ : Continuous π) :
    Lp 𝕜 2 (haarProb G) :=
  ContinuousMap.toLp 2 (haarProb G) 𝕜 (character π hπ)

variable (π : ContRepresentation 𝕜 G V) (hπ : Continuous π)

theorem characterLp_def :
    characterLp π hπ = ContinuousMap.toLp 2 (haarProb G) 𝕜 (character π hπ) :=
  (rfl)

/-- A character in $`L^2` is represented, almost everywhere, by the trace of the action. -/
theorem coeFn_characterLp :
    characterLp π hπ =ᵐ[haarProb G] fun g ↦ LinearMap.trace 𝕜 V (π g : V →ₗ[𝕜] V) := by
  filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := 𝕜) (p := 2) (haarProb G)
    (character π hπ)] with g hg
  rw [characterLp_def, hg, character_apply]

end CharacterLp

section CompactGroup

variable {𝕜 G V W : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
  [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [FiniteDimensional 𝕜 W]

variable (π : ContRepresentation 𝕜 G V) (hπ : Continuous π)

/-- *The $`L^2` inner product of two characters is a double sum of inner products of diagonal matrix
coefficients.* The two arguments are transposed on the right-hand side because a character is the
_conjugate_ of the sum of its diagonal matrix coefficients
({name}`ContRepresentation.star_character`).

This is the identity through which both orthogonality relations below are read off the Schur
orthogonality relations for matrix coefficients. -/
theorem inner_characterLp_eq_sum (ρ : ContRepresentation 𝕜 G W) (hρ : Continuous ρ)
    {ι κ : Type*} [Fintype ι] [Fintype κ] (e : OrthonormalBasis ι 𝕜 V)
    (f : OrthonormalBasis κ 𝕜 W) :
    ⟪characterLp π hπ, characterLp ρ hρ⟫_𝕜 =
      ∑ i, ∑ k, ⟪matrixCoeffLp ρ hρ (f k) (f k), matrixCoeffLp π hπ (e i) (e i)⟫_𝕜 := by
  -- Conjugating both scalar-valued functions transposes their `L²` pairing.
  have hstar :
      ⟪ContinuousMap.toLp 2 (haarProb G) 𝕜 (star (character ρ hρ)),
        ContinuousMap.toLp 2 (haarProb G) 𝕜 (star (character π hπ))⟫_𝕜 =
      ⟪characterLp π hπ, characterLp ρ hρ⟫_𝕜 := by
    simp [characterLp_def, ContinuousMap.inner_toLp, mul_comm]
  rw [star_character ρ hρ f, star_character π hπ e, map_sum, map_sum] at hstar
  simp only [← matrixCoeffLp_def, sum_inner, inner_sum] at hstar
  rw [← hstar, Finset.sum_comm]

end CompactGroup

section Normalization

variable {𝕜 G V : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [FiniteDimensional 𝕜 V]

variable (π : ContRepresentation 𝕜 G V) (hπ : Continuous π)

/-- *First character orthogonality.* The character of a finite-dimensional irreducible
representation of a compact group has $`L^2` inner product $`1` with itself.

Neither unitarity of {lean}`π` nor an inner product on its carrier is assumed, but {lean}`𝕜` must be
algebraically closed. The {lean}`[Finite G]` shadow of this statement is the diagonal half of
Mathlib's {name}`Representation.char_orthonormal`. -/
theorem character_orthonormal_self [IsAlgClosed 𝕜]
    (hirr : Representation.IsIrreducible π.toRepresentation) :
    ⟪characterLp π hπ, characterLp π hπ⟫_𝕜 = 1 := by
  classical
  let : Representation.IsIrreducible π.toRepresentation := hirr
  have hd : (Module.finrank 𝕜 V : 𝕜) ≠ 0 :=
    Representation.IsIrreducible.natCast_finrank_ne_zero hirr
  obtain ⟨f, hunitary⟩ := exists_isUnitary_congr_euclideanSpace π hπ
  have hπ' := f.continuous_congr hπ
  have hirr' := f.isIrreducible_congr hirr
  rw [characterLp_def, ← f.character_congr hπ', ← characterLp_def]
  set π' := ContinuousLinearEquiv.congr f π
  set e := EuclideanSpace.basisFun (Fin (Module.finrank 𝕜 V)) 𝕜
  -- Only the diagonal term of each inner sum survives, so each of the `d` rows contributes `d⁻¹`.
  have hrow : ∀ i, ∑ k, ⟪matrixCoeffLp π' hπ' (e k) (e k), matrixCoeffLp π' hπ' (e i) (e i)⟫_𝕜 =
      (Module.finrank 𝕜 V : 𝕜)⁻¹ := by
    intro i
    simp only [π'.schur_orthogonality_basis hπ' hunitary hirr' e]
    rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk]) (by simp)]
    simp
  rw [inner_characterLp_eq_sum π' hπ' π' hπ' e e, Finset.sum_congr rfl fun i _ ↦ hrow i,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hd]

/-- Over an algebraically closed field, the character of a finite-dimensional irreducible
representation is a *unit vector* of $`L^2(G)`. This is {name}`character_orthonormal_self` in norm
form; it is the normalization that makes the irreducible characters an orthonormal system rather
than merely an orthogonal one. -/
theorem norm_characterLp_eq_one [IsAlgClosed 𝕜]
    (hirr : Representation.IsIrreducible π.toRepresentation) :
    ‖characterLp π hπ‖ = 1 := by
  rw [norm_eq_sqrt_re_inner (𝕜 := 𝕜), character_orthonormal_self π hπ hirr]
  simp

end Normalization

section Orthogonality

variable {𝕜 G V W : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
  [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [FiniteDimensional 𝕜 W]

local instance instCompleteSpaceCharacterDomain : CompleteSpace V :=
  FiniteDimensional.completeSpace 𝕜 V

local instance instCompleteSpaceCharacterCodomain : CompleteSpace W :=
  FiniteDimensional.completeSpace 𝕜 W

variable (π : ContRepresentation 𝕜 G V) (hπ : Continuous π)

/-- The second character orthogonality relation for a unitary {lean}`π` on an inner product space;
the general statement {forward}`ContRepresentation.character_orthonormal_distinct` reduces to it. -/
private theorem character_orthonormal_distinct_of_isUnitary (ρ : ContRepresentation 𝕜 G W)
    (hρ : Continuous ρ) (hunitary : IsUnitary π)
    (hdistinct : ∀ f : ContIntertwiningMap ρ π, f.toContinuousLinearMap = 0) :
    ⟪characterLp π hπ, characterLp ρ hρ⟫_𝕜 = 0 := by
  let : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ 𝕜 V
  rw [inner_characterLp_eq_sum π hπ ρ hρ (stdOrthonormalBasis 𝕜 V) (stdOrthonormalBasis 𝕜 W)]
  simp [schur_orthogonality_distinct ρ hρ π hπ hunitary hdistinct]

end Orthogonality

section SecondOrthogonality

variable {𝕜 G V W : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [FiniteDimensional 𝕜 V]
  [NormedAddCommGroup W] [NormedSpace 𝕜 W] [FiniteDimensional 𝕜 W]

/-- *Second character orthogonality.* If there is no nonzero continuous intertwiner $`\rho \to \pi`,
the characters of {lean}`π` and {lean}`ρ` are orthogonal in $`L^2(G)`.

Neither unitarity of {lean}`π` nor an inner product on either carrier is assumed. Schur's lemma is
not invoked here; it is what supplies the hypothesis for a pair of inequivalent irreducibles. The
intertwiners are those $`\rho \to \pi` because {name}`inner_characterLp_eq_sum` transposes the two
arguments; see the module docstring. -/
theorem character_orthonormal_distinct (π : ContRepresentation 𝕜 G V) (hπ : Continuous π)
    (ρ : ContRepresentation 𝕜 G W) (hρ : Continuous ρ)
    (hdistinct : ∀ f : ContIntertwiningMap ρ π, f.toContinuousLinearMap = 0) :
    ⟪characterLp π hπ, characterLp ρ hρ⟫_𝕜 = 0 := by
  obtain ⟨f, hunitary⟩ := exists_isUnitary_congr_euclideanSpace π hπ
  let g : W ≃L[𝕜] EuclideanSpace 𝕜 (Fin (Module.finrank 𝕜 W)) :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  have hπ' := f.continuous_congr hπ
  have hρ' := g.continuous_congr hρ
  rw [characterLp_def, characterLp_def, ← f.character_congr hπ', ← g.character_congr hρ',
    ← characterLp_def, ← characterLp_def]
  refine character_orthonormal_distinct_of_isUnitary _ hπ' _ hρ' hunitary fun φ ↦ ?_
  refine ContinuousLinearMap.ext fun w ↦ ?_
  have h := congr($(hdistinct (((π.congrEquiv f).symm.toContIntertwiningMap).comp
    (φ.comp (ρ.congrEquiv g).toContIntertwiningMap))) (g.symm w))
  simpa using h

end SecondOrthogonality

end ContRepresentation
