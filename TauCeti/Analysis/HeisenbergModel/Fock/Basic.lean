/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import TauCeti.Analysis.HeisenbergModel.WeilOperators
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.NoncompactPart
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.SecondCountable
import TauCeti.Analysis.Matrix.DeterminantBound.L2OpNorm
import TauCeti.Analysis.Complex.Circle.Basic
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.LinearAlgebra.Matrix.Diagonal.Sign
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.Analysis.SpecialFunctions.Gaussian.Accretive.Basic
import TauCeti.Analysis.SpecialFunctions.Gaussian.Reproducing
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.MeasurePreserving
import TauCeti.Analysis.HeisenbergModel.Transport
import TauCeti.Analysis.Normed.Ring.Units
import TauCeti.MeasureTheory.Function.Lp.SMulMeasure
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Fock model of $`U(\varepsilon)`: datum, vacuum and multiplier

For a finite type $`\iota` and signs $`\varepsilon : \iota \to \mathbb{Z}^x`, let $`U(\varepsilon)`
be the unitary group of the hermitian form
$`\operatorname{star}(x) \cdot \operatorname{diag}(\varepsilon)\, y` on $`\iota \to \mathbb{C}`
({forward_lean (ns := TauCeti.Fock)}`Matrix.unitaryGroupOf (signMatrix ε)`, which is $`U(p, q)`
for $`p` positive and $`q` negative signs). This file builds the Fock model of the Weil
representation of $`U(\varepsilon)` as a reproducing model in the sense of
{name}`TauCeti.ReproducingModel`.

The Heisenberg datum on $`\iota \to \mathbb{C}` is
$`\beta_{\varepsilon}(x, y) = \exp ((y^* \varepsilon x - x^* \varepsilon y) / 2)`, the measure is
$`\pi^{-|\iota|} dx`, and the Gaussian $`e(x) = \exp(-|x|^2 / 2)` is a vacuum: with the holomorphic
coordinates $`\zeta(x)(i) = \operatorname{conj}(x(i))` for $`\varepsilon i = 1` and
$`\zeta(x) i = x i` for $`\varepsilon i = -1`, a translate of the vacuum is
$`\beta_{\varepsilon}(y, x) e(x - y) = e(x) e(y) \exp\left(\sum_i \operatorname{conj}(\zeta(y)(i)) \zeta(x)(i)\right)`,
so the vacuum identity is the Gaussian reproducing formula
{name}`TauCeti.integral_cexp_reproducing`.

The group $`U(\varepsilon)` acts on $`\iota \to \mathbb{C}` by matrices, preserving
$`\beta_{\varepsilon}` and the measure, and
$`\Delta_{\infty}(u) = \operatorname{conj}(\det u_{--})`, for the block $`u_{--}` of $`u` on the
indices of sign $`-1`, is a multiplier. Its cocycle is trivial: the double integral defining it is
the Gaussian $`\exp(-z^*(A, z))` on $`(\iota \to \mathbb{C})^2` of the strictly accretive matrix
$`A = \tfrac{1}{2} (J^* J + (1, 1 + \varepsilon; 1 - \varepsilon, 1))`,
$`J = \operatorname{diag}(h, g(h))`, whose integral is $`\pi^{2|\iota|} / \det A`
({name}`TauCeti.integral_cexp_neg_star_dotProduct_mulVec`), and $`A` factors into three block
matrices whose determinants give
$`\det A = \Delta_{\infty}(g) \Delta_{\infty}(h) \Delta_{\infty}((g h)^{-1})`. So the Weil operators
of $`\Delta_{\infty}` form a jointly continuous representation $`\omega_{\varepsilon}` of
$`U(\varepsilon)` on the Fock space $`\mathcal{F}(\varepsilon) = M(\beta_{\varepsilon}, e)`
preserving $`\langle \cdot, \cdot \rangle`, with
$`\|\omega_{\varepsilon}(u)\| \le \|e\| \|u\|^{|\iota|}` for the operator norm of the standard
hermitian norm.

## Main definitions

* {forward}`TauCeti.Fock.unitaryGroup`: the group $`U(\varepsilon)`, with topological group
  isomorphism {forward}`TauCeti.Fock.signMatrixEquiv` from
  $`U(\operatorname{diag}(\varepsilon))(\mathbb{C})` to $`U(\varepsilon)`.
* {forward}`TauCeti.Fock.indefiniteUnitaryGroupEquiv`: the topological group isomorphism from
  $`U(p, q)` to $`U(\varepsilon)` that sorts the indices of $`\varepsilon` into the positive ones
  $`p` and the others $`q`.
* {forward}`TauCeti.Fock.blockDiagonalSubalgebra`: the algebra of block diagonal matrices for the
  sign blocks of $`\varepsilon`, the centralizer of $`\operatorname{signMatrix}(\varepsilon)`.
* {forward}`TauCeti.Fock.diagTorus`: the diagonal torus of $`U(\varepsilon)`,
  {forward_lean (ns := Matrix)}`diag t` for {forward_lean (ns := TauCeti.Fock)}`(t : ι → Circle)`,
  with continuity {forward}`TauCeti.Fock.continuous_diagTorus`.
* {forward}`TauCeti.Fock.heisenbergDatum`, {forward}`TauCeti.Fock.gaussian`,
  {forward}`TauCeti.Fock.measure`: $`\beta_{\varepsilon}`, $`e` and $`\pi^{-|\iota|} dx`.
* {forward}`TauCeti.Fock.holomorphicCoord`: the holomorphic coordinates $`\zeta`.
* {forward}`TauCeti.Fock.multiplier`: the multiplier $`\Delta_{\infty}`.
* {forward}`TauCeti.Fock.FockSpace`, {forward}`TauCeti.Fock.weilRep`: the Fock space
  $`\mathcal{F}(\varepsilon)` and the Weil representation $`\omega_{\varepsilon}`.

## Main results

* {forward}`TauCeti.Fock.gaussian_mulVec_of_conjTranspose_mul_self`,
  {forward}`TauCeti.Fock.gaussian_mulVec_of_mem_matrixUnitaryGroup`: the Gaussian is invariant under
  matrices with orthonormal columns, in particular unitary matrices; the proof is adapted from
  Tau Ceti pull request #51036 by sqrt-of-2.
* {forward}`TauCeti.Fock.measurePreserving_mulVec_of_conjTranspose_mul_self`: a matrix with
  orthonormal columns between index sets of the same size preserves the measure
  $`\pi^{-|\iota|} dx`.
* {forward}`TauCeti.Fock.heisenbergDatum_mul_gaussian`, {forward}`TauCeti.Fock.isVacuum_gaussian`:
  the reproducing kernel of the Gaussian, and the Gaussian is a vacuum.
* {forward}`TauCeti.Fock.measurePreserving_holomorphicCoord`: $`\zeta` preserves the measure
  $`\pi^{-|\iota|} dx`.
* {forward}`TauCeti.Fock.cocycle_multiplier`: the cocycle of $`\Delta_{\infty}` is trivial, so
  $`\Delta_{\infty}` does not vanish ({forward}`TauCeti.Fock.multiplier_ne_zero`).
* {forward}`TauCeti.Fock.norm_multiplier_le`, {forward}`TauCeti.Fock.norm_weilRep_le`,
  {forward}`TauCeti.Fock.continuous_weilRep`: the bounds $`|\Delta_{\infty}(u)| \le \|u\|^{|\iota|}`
  and $`\|\omega_{\varepsilon}(u)\| \le \|e\| \|u\|^{|\iota|}`, and the joint continuity of
  $`\omega_{\varepsilon}`.
* {forward}`TauCeti.Fock.weilRep_vacuum_apply_zero`: the overlap of $`\omega_{\varepsilon}(u) e`
  with the vacuum is $`(\omega_{\varepsilon}(u) e)(0) = \det(u_{--})^{-1}`.
* {forward}`TauCeti.Fock.mem_blockDiagonalSubalgebra_iff_exists_fromBlocks`: the block diagonal
  matrices for $`\varepsilon` are the matrices $`\operatorname{diag}(a, b)`, with blocks on the
  indices of sign $`1` and $`-1`.
* {forward}`TauCeti.Fock.mem_unitarySubgroup_of_signBlocks`: an element of $`U(\varepsilon)` that
  does not mix the signs of $`\varepsilon` is a unitary matrix.
* {forward}`Matrix.compactPart_mem_blockDiagonalSubalgebra`,
  {forward}`Matrix.compactPart_eq_self_iff_mem_blockDiagonalSubalgebra`: the $`\varepsilon`-compact
  part of any matrix lies in {forward_lean (ns := TauCeti.Fock)}`blockDiagonalSubalgebra ε`, and a
  matrix equals its own $`\varepsilon`-compact part iff it lies there.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic,
PBC), file src/Lib/Weil/Fock/Basic.lean (New.Fock.realHeisenberg, New.Fock.realVac,
New.Fock.posProj, New.Fock.holomorphicCoord, the source's lemma equating the sign principal minor
with a determinant, New.Fock.realMultiplier, the source's norm bound for the real multiplier, the
source's reproducing kernel lemma for the real vacuum, the source's lemma that the real vacuum is a
vacuum, the source's cocycle identity for the real multiplier, New.Fock.realAction,
New.Fock.fockSpace, New.Fock.realWeil), with the source's value at zero of the real Weil operators
on the vacuum from src/Lib/Weil/Fock/PolynomialVectors.lean and the source's norm bound for the real
Weil operators from [src/Lib/Weil/Fock/OscillatorPair.lean][OscillatorPair]. The vacuum identity
uses Tau Ceti's Gaussian reproducing formula in place of the source's accretive Gaussian integral.
{forward (full := TauCeti.Fock.measurePreserving_mulVec_of_conjTranspose_mul_self)}`measurePreserving_mulVec_of_conjTranspose_mul_self`
generalises the change of variables in the source's change-of-variables lemma for adapted splittings
in src/Lib/Weil/MixedModel/RealTheta.lean of
https://github.com/leanprover-community/riemann-hypothesis at commit
[bc0e48a9c6][riemannhypothesis-bc0e48a] (Apache 2.0, descended from grh-lean). The subalgebra
{forward (full := TauCeti.Fock.blockDiagonalSubalgebra)}`blockDiagonalSubalgebra` and the diagonal
torus {forward (full := TauCeti.Fock.diagTorus)}`diagTorus` below follow New.blockDiagAlg and
New.diagTorus in src/Lib/DiscreteSeries/FlenstedJensen/Defs.lean (grh-lean at 72fead1), and
{forward (full := TauCeti.Fock.mem_blockDiagonalSubalgebra_iff_exists_fromBlocks)}`mem_blockDiagonalSubalgebra_iff_exists_fromBlocks`
follows the source's sign-block lemma in src/Lib/DiscreteSeries/FlenstedJensen/FlagDensities.lean
there.

## References

* V. Bargmann, *On a Hilbert space of analytic functions and an associated integral transform,
  part I*, Comm. Pure Appl. Math. 14 (1961), 187–214.
* M. Kashiwara, M. Vergne, _On the Segal–Shale–Weil representations and harmonic polynomials_,
  Invent. Math. 44 (1978), 1–48.
* R. Howe, _Transcending classical invariant theory_, J. Amer. Math. Soc. 2 (1989), 535–552.
* G. B. Folland, _Harmonic analysis in phase space_, Ann. of Math. Stud. 122 (1989), Chapter 1.

[OscillatorPair]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/Fock/OscillatorPair.lean
[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
-/

public noncomputable section

open MeasureTheory Matrix Complex Finset
open scoped ComplexConjugate ComplexOrder

namespace TauCeti.Fock

variable {ι : Type*}

/-! ### Signs and the sign matrix -/

section Signs

variable {ε : ι → ℤˣ}

@[simp]
theorem sign_mul_sign (i : ι) : ((ε i : ℤ) : ℂ) * ((ε i : ℤ) : ℂ) = 1 := by
  rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]

theorem conj_sign (i : ι) : conj ((ε i : ℤ) : ℂ) = ((ε i : ℤ) : ℂ) := by
  simp

theorem norm_sign (i : ι) : ‖((ε i : ℤ) : ℂ)‖ = 1 := by
  rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]

end Signs

section SignMatrix

variable [DecidableEq ι] (ε : ι → ℤˣ)

/-- The diagonal matrix $`\operatorname{diag}(\varepsilon)` of a sign vector
$`\varepsilon : \iota \to \mathbb{Z}^x`, over $`\mathbb{C}`. -/
def signMatrix : Matrix ι ι ℂ := diagonal fun i ↦ ((ε i : ℤ) : ℂ)

theorem signMatrix_eq_diagonal : signMatrix ε = diagonal fun i ↦ ((ε i : ℤ) : ℂ) := (rfl)

/-- The sign matrix of the constant sign vector $`1` is the identity matrix. -/
@[simp]
theorem signMatrix_one : signMatrix (1 : ι → ℤˣ) = 1 := by
  simp [signMatrix_eq_diagonal]

variable {ε}

@[simp]
theorem conjTranspose_signMatrix : (signMatrix ε)ᴴ = signMatrix ε := by
  simp [signMatrix]

@[simp]
theorem signMatrix_mul_signMatrix [Fintype ι] : signMatrix ε * signMatrix ε = 1 := by
  simp [signMatrix, diagonal_mul_diagonal, ← diagonal_one]

end SignMatrix

section UnitaryGroup

variable [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ}

theorem isUnit_signMatrix : IsUnit (signMatrix ε) :=
  ⟨⟨_, _, signMatrix_mul_signMatrix, signMatrix_mul_signMatrix⟩, rfl⟩

theorem signMatrix_mem_unitary : signMatrix ε ∈ unitary (Matrix ι ι ℂ) := by
  rw [signMatrix_eq_diagonal]
  exact diagonal_intCast_units_mem_unitary ε

theorem inv_signMatrix : (signMatrix ε)⁻¹ = signMatrix ε :=
  inv_eq_left_inv signMatrix_mul_signMatrix

/-! ### The unitary group, block diagonal matrices and the diagonal torus -/

variable (ε) in
/-- The unitary group $`U(\varepsilon)` of the hermitian form
$`\operatorname{star}(x) \cdot \operatorname{diag}(\varepsilon)\, y` on $`\iota \to \mathbb{C}`. -/
abbrev unitaryGroup : Subgroup (GL ι ℂ) := Matrix.unitaryGroupOf (signMatrix ε)

variable (ε) in
/-- The topological group isomorphism from $`U(\operatorname{diag}(\varepsilon))(\mathbb{C})` to
$`U(\varepsilon)` given by {name}`TauCeti.Fock.signMatrix_eq_diagonal`. -/
def signMatrixEquiv :
    unitaryGroupOf (diagonal fun i ↦ ((ε i : ℤ) : ℂ)) ≃ₜ* unitaryGroup ε :=
  { MulEquiv.subgroupCongr (congrArg unitaryGroupOf (signMatrix_eq_diagonal ε)).symm with
    continuous_toFun := continuous_induced_rng.2 continuous_subtypeVal
    continuous_invFun := continuous_induced_rng.2 continuous_subtypeVal }

variable (ε) in
/-- {name}`signMatrixEquiv` preserves the underlying matrix in {lean}`GL ι ℂ`. -/
@[simp]
theorem coe_signMatrixEquiv (u : unitaryGroupOf (diagonal fun i ↦ ((ε i : ℤ) : ℂ))) :
    (signMatrixEquiv ε u : GL ι ℂ) = u :=
  MulEquiv.subgroupCongr_apply (congrArg unitaryGroupOf (signMatrix_eq_diagonal ε)).symm u

variable (ε) in
/-- {lean}`(signMatrixEquiv ε).symm` preserves the underlying matrix in {lean}`GL ι ℂ`. -/
@[simp]
theorem coe_signMatrixEquiv_symm (u : unitaryGroup ε) :
    ((signMatrixEquiv ε).symm u : GL ι ℂ) = u :=
  MulEquiv.subgroupCongr_symm_apply (congrArg unitaryGroupOf (signMatrix_eq_diagonal ε)).symm u

omit [Fintype ι] in
variable (ε) in
/-- Sorting the indices of {lean}`ε` into the positive ones and the others turns
{forward_lean (ns := Matrix)}`diag ε` into the form $`\operatorname{diag}(1, -1)` of $`U(p, q)`. -/
theorem signMatrix_eq_reindex_indefiniteDiagonal :
    signMatrix ε = reindex (Equiv.sumCompl fun i ↦ ε i = 1) (Equiv.sumCompl fun i ↦ ε i = 1)
      (LieAlgebra.Orthogonal.indefiniteDiagonal {i // ε i = 1} {i // ¬ε i = 1} ℂ) := by
  rw [LieAlgebra.Orthogonal.indefiniteDiagonal, reindex_apply, submatrix_diagonal_equiv,
    signMatrix_eq_diagonal]
  congr 1
  funext i
  rcases Int.units_eq_one_or (ε i) with hi | hi
  · simp [Equiv.sumCompl_symm_apply_of_pos (p := fun i ↦ ε i = 1) hi, hi]
  · have hi' : ¬ε i = 1 := by simp [hi]
    simp [Equiv.sumCompl_symm_apply_of_neg (p := fun i ↦ ε i = 1) hi', hi]

/-- Sorting the indices of {lean}`ε` turns a Gram matrix for {forward_lean (ns := Matrix)}`diag ε`
into one for $`\operatorname{diag}(1, -1)`. -/
theorem conjTranspose_submatrix_mul_signMatrix_mul_submatrix {b : Type*}
    (X : Matrix ({i // ε i = 1} ⊕ {i // ¬ε i = 1}) b ℂ) :
    (X.submatrix (Equiv.sumCompl fun i ↦ ε i = 1).symm id)ᴴ * signMatrix ε *
        X.submatrix (Equiv.sumCompl fun i ↦ ε i = 1).symm id =
      Xᴴ * LieAlgebra.Orthogonal.indefiniteDiagonal {i // ε i = 1} {i // ¬ε i = 1} ℂ * X := by
  rw [signMatrix_eq_reindex_indefiniteDiagonal ε, reindex_apply, conjTranspose_submatrix,
    submatrix_mul_equiv, submatrix_mul_equiv, submatrix_id_id]

variable (ε) in
/-- The topological group isomorphism from $`U(p, q)` to $`U(\varepsilon)`, where $`U(p, q)` is the
unitary group of $`\operatorname{diag}(1, -1)` for the positive indices $`p` of {lean}`ε` and the
others $`q`, that renumbers rows and columns by sorting the indices of {lean}`ε`
({name}`TauCeti.Fock.signMatrix_eq_reindex_indefiniteDiagonal`). -/
def indefiniteUnitaryGroupEquiv :
    TauCeti.Matrix.indefiniteUnitaryGroup {i // ε i = 1} {i // ¬ε i = 1} ℂ ≃ₜ* unitaryGroup ε :=
  (GeneralLinearGroup.reindexContinuousMulEquiv ℂ (Equiv.sumCompl fun i ↦ ε i = 1)).ofSubgroups
    _ _ <| by
    rw [unitaryGroup, signMatrix_eq_reindex_indefiniteDiagonal,
      ← Equiv.map_reindexGL_unitaryGroupOf]
    refine congrArg (fun f ↦ Subgroup.map f _) (MonoidHom.ext fun g ↦ ?_)
    exact congrFun (GeneralLinearGroup.coe_reindexContinuousMulEquiv _) g

variable (ε) in
/-- The image of {lean}`g` under {name}`indefiniteUnitaryGroupEquiv` is {lean}`g` with rows and
columns renumbered. -/
@[simp]
theorem coe_indefiniteUnitaryGroupEquiv
    (g : TauCeti.Matrix.indefiniteUnitaryGroup {i // ε i = 1} {i // ¬ε i = 1} ℂ) :
    (indefiniteUnitaryGroupEquiv ε g : GL ι ℂ) = (Equiv.sumCompl fun i ↦ ε i = 1).reindexGL ℂ g :=
  Units.ext <| by simp [indefiniteUnitaryGroupEquiv]

variable (ε) in
/-- The image of {lean}`g` under {lean}`(indefiniteUnitaryGroupEquiv ε).symm` is {lean}`g` with rows
and columns renumbered back. -/
@[simp]
theorem coe_indefiniteUnitaryGroupEquiv_symm (g : unitaryGroup ε) :
    ((indefiniteUnitaryGroupEquiv ε).symm g : GL ({i // ε i = 1} ⊕ {i // ¬ε i = 1}) ℂ) =
      (Equiv.sumCompl fun i ↦ ε i = 1).symm.reindexGL ℂ g :=
  Units.ext <| by simp [indefiniteUnitaryGroupEquiv]

/-- $`U(\varepsilon)` is locally compact, being a closed subset of the matrices. -/
instance : LocallyCompactSpace (unitaryGroup ε) :=
  (unitaryGroupOf.isClosedEmbedding_val isUnit_signMatrix).locallyCompactSpace

/-- For the constant sign vector $`1`, $`U(1)` is the unitary subgroup of {lean}`GL ι ℂ`. -/
theorem unitaryGroup_one : unitaryGroup (1 : ι → ℤˣ) = unitarySubgroup (GL ι ℂ) := by
  rw [unitaryGroup, signMatrix_one, unitaryGroupOf_one]

/-- $`U(1)` is compact, being the unitary subgroup of {lean}`GL ι ℂ`. -/
instance : CompactSpace (unitaryGroup (1 : ι → ℤˣ)) :=
  isCompact_iff_compactSpace.1 <| by
    rw [unitaryGroup_one]
    exact Matrix.GeneralLinearGroup.isCompact_unitarySubgroup

/-- For $`g \in U(\varepsilon)`, {lean}`g • x = ((g : GL ι ℂ) : Matrix ι ι ℂ) *ᵥ x`. -/
theorem smul_def (g : unitaryGroup ε) (x : ι → ℂ) :
    g • x = ((g : GL ι ℂ) : Matrix ι ι ℂ) *ᵥ x := rfl

/-- The algebra of complex matrices commuting with {forward_lean (ns := Matrix)}`diag ε`, that is,
the block diagonal matrices for the sign blocks of {lean}`ε`: the centralizer of the sign matrix
{lean}`TauCeti.Fock.signMatrix ε`. -/
def blockDiagonalSubalgebra (ε : ι → ℤˣ) : Subalgebra ℂ (Matrix ι ι ℂ) :=
  Subalgebra.centralizer ℂ {signMatrix ε}

/-- Definitional unfolding of {name}`TauCeti.Fock.blockDiagonalSubalgebra`. -/
theorem blockDiagonalSubalgebra_def (ε : ι → ℤˣ) :
    blockDiagonalSubalgebra ε = Subalgebra.centralizer ℂ {signMatrix ε} := (rfl)

/-- A matrix lies in {lean}`TauCeti.Fock.blockDiagonalSubalgebra ε` if and only if it commutes with
the sign matrix {forward_lean (ns := Matrix)}`diag ε`. -/
theorem mem_blockDiagonalSubalgebra {ε : ι → ℤˣ} {x : Matrix ι ι ℂ} :
    x ∈ blockDiagonalSubalgebra ε ↔ Commute x (signMatrix ε) := by
  rw [blockDiagonalSubalgebra_def, Subalgebra.mem_centralizer_iff]
  exact ⟨fun h ↦ (h _ (Set.mem_singleton _)).symm, fun h _ hy ↦
    (Set.mem_singleton_iff.mp hy) ▸ h.symm⟩

/-- A matrix lies in {lean}`TauCeti.Fock.blockDiagonalSubalgebra ε` if and only if its entries
vanish across the sign blocks: $`x(i, j) = 0` whenever $`\varepsilon i \ne \varepsilon j`. -/
theorem mem_blockDiagonalSubalgebra_iff_apply_eq_zero {ε : ι → ℤˣ} {x : Matrix ι ι ℂ} :
    x ∈ blockDiagonalSubalgebra ε ↔ ∀ i j, ε i ≠ ε j → x i j = 0 := by
  rw [mem_blockDiagonalSubalgebra, signMatrix_eq_diagonal, Commute.symm_iff]
  refine TauCeti.commute_diagonal_iff.trans ?_
  constructor
  · intro h i j hij
    exact h i j (fun hceq ↦ hij (Units.ext (Int.cast_injective hceq)))
  · intro h i j hcast
    exact h i j (fun heq ↦ hcast (by rw [heq]))

/-- An element of $`U(\varepsilon)` that does not mix the signs of {lean}`ε` is a unitary matrix. -/
theorem mem_unitarySubgroup_of_signBlocks (g : unitaryGroup ε)
    (hg : ∀ i j, ε i ≠ ε j → ((g : GL ι ℂ) : Matrix ι ι ℂ) i j = 0) :
    (g : GL ι ℂ) ∈ unitarySubgroup (GL ι ℂ) :=
  mem_unitarySubgroup_GL_iff_mem_unitaryGroup.2 <|
    (Matrix.mem_unitary_iff_commute_of_mem_unitaryGroupOf isUnit_signMatrix g.property).2 <|
      mem_blockDiagonalSubalgebra.1 (mem_blockDiagonalSubalgebra_iff_apply_eq_zero.2 hg)

/-- An element of $`U(\varepsilon)` that agrees with the identity outside the negative block is a
unitary matrix. -/
theorem mem_unitarySubgroup_of_negRows (g : unitaryGroup ε)
    (hg : ∀ i j, ε i ≠ -1 ∨ ε j ≠ -1 → g.val.val i j = (1 : Matrix ι ι ℂ) i j) :
    g.val ∈ unitarySubgroup (GL ι ℂ) := by
  refine mem_unitarySubgroup_of_signBlocks g fun i j hij ↦ ?_
  have hpos : ε i ≠ -1 ∨ ε j ≠ -1 := by
    by_cases hi : ε i = -1
    · exact Or.inr (fun hj ↦ hij (hi.trans hj.symm))
    · exact Or.inl hi
  rw [hg i j hpos, Matrix.one_apply_ne (fun h ↦ hij (congrArg ε h))]

/-- A matrix is block diagonal for {lean}`ε` if and only if it is $`\operatorname{diag}(a, b)` for a
matrix $`a` on the indices of sign $`1` and a matrix $`b` on the other indices, those of sign $`-1`.
-/
theorem mem_blockDiagonalSubalgebra_iff_exists_fromBlocks {ε : ι → ℤˣ}
    {x : Matrix ι ι ℂ} :
    x ∈ blockDiagonalSubalgebra ε ↔
      ∃ (a : Matrix {i // ε i = 1} {i // ε i = 1} ℂ) (b : Matrix {i // ¬ε i = 1} {i // ¬ε i = 1} ℂ),
        reindex (Equiv.sumCompl (ε · = 1)) (Equiv.sumCompl (ε · = 1)) (fromBlocks a 0 0 b) = x := by
  rw [mem_blockDiagonalSubalgebra_iff_apply_eq_zero]
  refine ⟨fun hx ↦ ⟨x.toBlock (ε · = 1) (ε · = 1), x.toBlock (¬ε · = 1) (¬ε · = 1), ?_⟩, ?_⟩
  · rw [← Equiv.eq_symm_apply]
    ext (i | i) (j | j)
    · simp
    · simpa using (hx i j fun h ↦ j.property (h ▸ i.property)).symm
    · simpa using (hx i j fun h ↦ i.property (h ▸ j.property)).symm
    · simp
  · rintro ⟨a, b, rfl⟩ i j hij
    obtain ⟨i | i, rfl⟩ := (Equiv.sumCompl (ε · = 1)).surjective i <;>
      obtain ⟨j | j, rfl⟩ := (Equiv.sumCompl (ε · = 1)).surjective j
    · exact absurd (i.property.trans j.property.symm) hij
    · simp
    · simp
    · exact absurd (((Int.units_eq_one_or _).resolve_left i.property).trans
        ((Int.units_eq_one_or _).resolve_left j.property).symm) hij

/-- Every diagonal matrix lies in {lean}`TauCeti.Fock.blockDiagonalSubalgebra ε`. -/
@[simp]
theorem diagonal_mem_blockDiagonalSubalgebra (ε : ι → ℤˣ) (d : ι → ℂ) :
    Matrix.diagonal d ∈ blockDiagonalSubalgebra ε := by
  rw [mem_blockDiagonalSubalgebra_iff_apply_eq_zero]
  intro i j hij
  exact Matrix.diagonal_apply_ne d fun h ↦ hij (congrArg ε h)

/-- The {lean}`ε`-compact part of any matrix lies in {lean}`TauCeti.Fock.blockDiagonalSubalgebra ε`.
-/
@[simp]
theorem _root_.Matrix.compactPart_mem_blockDiagonalSubalgebra (ε : ι → ℤˣ) (x : Matrix ι ι ℂ) :
    Matrix.compactPart ε x ∈ blockDiagonalSubalgebra ε := by
  rw [mem_blockDiagonalSubalgebra_iff_apply_eq_zero]
  intro i j hij
  simp [hij]

/-- A matrix equals its own
{lean}`(Matrix.compactPart ε : Matrix ι ι ℂ → Matrix ι ι ℂ)` if and only if it lies in
{lean}`TauCeti.Fock.blockDiagonalSubalgebra ε`. -/
theorem _root_.Matrix.compactPart_eq_self_iff_mem_blockDiagonalSubalgebra {ε : ι → ℤˣ}
    {x : Matrix ι ι ℂ} :
    Matrix.compactPart ε x = x ↔ x ∈ blockDiagonalSubalgebra ε :=
  ⟨fun h ↦ h ▸ Matrix.compactPart_mem_blockDiagonalSubalgebra ε x, fun hx ↦ by
    ext i j
    by_cases hsign : ε i = ε j
    · simp [hsign]
    · simp [hsign, mem_blockDiagonalSubalgebra_iff_apply_eq_zero.1 hx i j hsign]⟩

/-- For the sign vector $`\varepsilon = 1` the block diagonal algebra is everything: the sign
matrix $`\operatorname{diag}(1)` is the identity, which commutes with every matrix. -/
@[simp]
theorem blockDiagonalSubalgebra_one : blockDiagonalSubalgebra (1 : ι → ℤˣ) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  rw [mem_blockDiagonalSubalgebra, signMatrix_one]
  exact Commute.one_right x

/-- The diagonal matrix {forward_lean (ns := Matrix)}`diag t` preserves the form
{forward_lean (ns := Matrix)}`diag ε`: on each diagonal entry, conjugation acts through
$`\operatorname{star}(t(i)) \cdot t(i) = 1`. -/
theorem star_diagonal_mul_signMatrix_mul_diagonal (ε : ι → ℤˣ) (t : ι → Circle) :
    star (Matrix.diagonal fun i ↦ (t i : ℂ)) * signMatrix ε *
      Matrix.diagonal (fun i ↦ (t i : ℂ)) = signMatrix ε := by
  rw [signMatrix_eq_diagonal, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  refine congrArg Matrix.diagonal (funext fun i ↦ ?_)
  simp only [Pi.star_apply]
  rw [mul_assoc, mul_left_comm, Unitary.star_mul_self_of_mem (t i).coe_mem_unitary, mul_one]

/-- The *diagonal torus*: for a tuple $`t` of complex numbers of modulus one, the diagonal matrix
{forward_lean (ns := Matrix)}`diag t` as an element of the unitary group $`U(\varepsilon)`, as a
monoid homomorphism in $`t`. It preserves the form {forward_lean (ns := Matrix)}`diag ε` because
conjugation acts on each diagonal entry by its inverse. -/
def diagTorus (ε : ι → ℤˣ) : (ι → Circle) →* unitaryGroup ε where
  toFun t := Matrix.unitaryGroupOf.ofMatrix isUnit_signMatrix
    (Matrix.diagonal fun i ↦ (t i : ℂ)) (star_diagonal_mul_signMatrix_mul_diagonal ε t)
  map_one' := by
    ext
    simp [Matrix.unitaryGroupOf.val_ofMatrix]
  map_mul' := by
    intro s t
    apply Matrix.unitaryGroupOf.ext
    simp only [Matrix.unitaryGroupOf.val_ofMatrix, Subgroup.coe_mul, Units.val_mul,
      Matrix.diagonal_mul_diagonal, Pi.mul_apply, Circle.coe_mul]

/-- The matrix underlying {lean}`TauCeti.Fock.diagTorus ε t` is
{forward_lean (ns := Matrix)}`diag t`. -/
@[simp]
theorem val_diagTorus (ε : ι → ℤˣ) (t : ι → Circle) :
    ((diagTorus ε t : GL ι ℂ) : Matrix ι ι ℂ) = Matrix.diagonal fun i ↦ (t i : ℂ) :=
  Matrix.unitaryGroupOf.val_ofMatrix _ _ _

/-- The diagonal torus map
{lean}`(TauCeti.Fock.diagTorus ε : (ι → Circle) →* TauCeti.Fock.unitaryGroup ε)` is continuous. -/
@[fun_prop]
theorem continuous_diagTorus (ε : ι → ℤˣ) : Continuous (diagTorus ε) := by
  refine Continuous.subtype_mk ?_ _
  rw [(IsOpenUnits.isOpenEmbedding_unitsVal (M := Matrix ι ι ℂ)).isEmbedding.continuous_iff]
  have hdiag : Continuous fun t : ι → Circle ↦ Matrix.diagonal fun i ↦ (t i : ℂ) :=
    Continuous.matrix_diagonal
      (continuous_pi fun i ↦ continuous_subtypeVal.comp (continuous_apply i))
  exact hdiag.congr fun t ↦ (val_diagTorus ε t).symm

end UnitaryGroup

/-! ### The signed hermitian form and the Heisenberg datum -/

section HeisenbergDatum

variable [Fintype ι]

theorem star_dotProduct_signMatrix_mulVec {ε : ι → ℤˣ} [DecidableEq ι] (x y : ι → ℂ) :
    star x ⬝ᵥ signMatrix ε *ᵥ y = ∑ i, ((ε i : ℤ) : ℂ) * (conj (x i) * y i) := by
  simp only [signMatrix, mulVec_diagonal, dotProduct, Pi.star_apply, RCLike.star_def]
  exact sum_congr rfl fun i _ ↦ by ring

variable [DecidableEq ι] {ε : ι → ℤˣ}

theorem conj_star_dotProduct_signMatrix_mulVec (x y : ι → ℂ) :
    conj (star x ⬝ᵥ signMatrix ε *ᵥ y) = star y ⬝ᵥ signMatrix ε *ᵥ x := by
  simp only [star_dotProduct_signMatrix_mulVec, map_sum, map_mul, conj_sign, conj_conj]
  exact sum_congr rfl fun i _ ↦ by ring

variable (ε) in
/-- The Heisenberg datum
$`\beta_{\varepsilon}(x, y) = \exp ((y^* \varepsilon x - x^* \varepsilon y) / 2)` on
$`\iota \to \mathbb{C}`, of modulus one since the exponent is purely imaginary. -/
def heisenbergDatum : HeisenbergDatum (ι → ℂ) where
  toFun x y := cexp ((star y ⬝ᵥ signMatrix ε *ᵥ x - star x ⬝ᵥ signMatrix ε *ᵥ y) / 2)
  map_add_left' x x' y := by
    rw [← Complex.exp_add]
    congr 1
    simp only [mulVec_add, dotProduct_add, star_add, add_dotProduct]
    ring
  map_add_right' x y y' := by
    rw [← Complex.exp_add]
    congr 1
    simp only [mulVec_add, dotProduct_add, star_add, add_dotProduct]
    ring
  apply_self' x := by simp
  norm_apply' x y := by
    rw [Complex.norm_exp, ← conj_star_dotProduct_signMatrix_mulVec]
    simp
  continuous_uncurry' := by
    simp only [star_dotProduct_signMatrix_mulVec]
    fun_prop

theorem heisenbergDatum_apply (x y : ι → ℂ) :
    heisenbergDatum ε x y =
      cexp ((star y ⬝ᵥ signMatrix ε *ᵥ x - star x ⬝ᵥ signMatrix ε *ᵥ y) / 2) := (rfl)

end HeisenbergDatum

/-! ### The Gaussian and the normalized measure -/

section Gaussian

variable [Fintype ι]

variable (ι) in
/-- The Gaussian $`e(x) = \exp(-|x|^2 / 2)` on $`\iota \to \mathbb{C}`, for the Euclidean norm
$`|x|`.
-/
def gaussian (x : ι → ℂ) : ℂ := cexp (-(∑ i, (‖x i‖ : ℂ) ^ 2) / 2)

theorem gaussian_apply (x : ι → ℂ) : gaussian ι x = cexp (-(∑ i, (‖x i‖ : ℂ) ^ 2) / 2) := (rfl)

/-- The Gaussian is $`1` at the origin. -/
@[simp]
theorem gaussian_zero : gaussian ι 0 = 1 := by
  simp [gaussian_apply]

/-- The modulus of the Gaussian: $`|e(x)| = \exp(-|x|^2 / 2)`. -/
theorem norm_gaussian (x : ι → ℂ) : ‖gaussian ι x‖ = Real.exp (-(∑ i, ‖x i‖ ^ 2) / 2) := by
  rw [gaussian_apply, Complex.norm_exp]
  congr 1
  simp [← ofReal_pow, -ofReal_sum]

/-- The Gaussian is positive, so it is its own modulus: $`(|e(x)| : \mathbb{C}) = e(x)`. -/
@[simp]
theorem ofReal_norm_gaussian (x : ι → ℂ) : (‖gaussian ι x‖ : ℂ) = gaussian ι x := by
  rw [norm_gaussian, gaussian_apply, Complex.ofReal_exp]
  norm_cast

/-- The Gaussian $`e(x) = \exp(-|x|^2 / 2)` is inverted by $`\exp(|x|^2 / 2)`. -/
theorem cexp_mul_gaussian (x : ι → ℂ) :
    cexp ((∑ i, (‖x i‖ : ℂ) ^ 2) / 2) * gaussian ι x = 1 := by
  rw [gaussian_apply, ← Complex.exp_add, neg_div, add_neg_cancel, Complex.exp_zero]

/-- The Gaussian $`e(x) = \exp(-|x|^2 / 2)` does not vanish. -/
@[simp]
theorem gaussian_ne_zero (x : ι → ℂ) : gaussian ι x ≠ 0 :=
  right_ne_zero_of_mul_eq_one (cexp_mul_gaussian x)

/-- $`\operatorname{conj}(e(x)) e(x) = \exp(-|x|^2)` for the Gaussian $`e`. -/
theorem conj_gaussian_mul_gaussian (x : ι → ℂ) :
    conj (gaussian ι x) * gaussian ι x = (Real.exp (-∑ i, ‖x i‖ ^ 2) : ℂ) := by
  rw [Complex.conj_mul', norm_gaussian, ← ofReal_pow, ← Real.exp_natCast_mul]
  congr 2
  ring

theorem gaussian_eq_exp_star_dotProduct (x : ι → ℂ) : gaussian ι x = cexp (-(star x ⬝ᵥ x) / 2) := by
  simp [gaussian, dotProduct, ← Complex.conj_mul']

@[fun_prop]
theorem continuous_gaussian : Continuous (gaussian ι) := by
  unfold gaussian
  fun_prop

variable (ι) in
/-- The measure $`\pi^{-|\iota|} dx` on $`\iota \to \mathbb{C}`, for Lebesgue measure $`dx`. -/
def measure : Measure (ι → ℂ) := ENNReal.ofReal ((1 / Real.pi) ^ Fintype.card ι) • volume

theorem measure_def :
    measure ι = ENNReal.ofReal ((1 / Real.pi) ^ Fintype.card ι) • volume := (rfl)

/-- Integrability for $`\mu = \pi^{-|\iota|} dx` is integrability for Lebesgue measure. -/
theorem integrable_measure_iff {E : Type*} [TopologicalSpace E] [ContinuousENorm E]
    {f : (ι → ℂ) → E} : Integrable f (measure ι) ↔ Integrable f := by
  rw [measure_def, ← ENNReal.ofNNReal_toNNReal, Measure.coe_nnreal_smul,
    ← memLp_one_iff_integrable, ← memLp_one_iff_integrable]
  exact memLp_smul_measure_nnreal_iff (by positivity)

instance : (measure ι).IsAddHaarMeasure :=
  Measure.IsAddHaarMeasure.smul _ (by simp [Real.pi_pos]) ENNReal.ofReal_ne_top

private theorem gaussian_eq_exp_sum (x : ι → ℂ) :
    gaussian ι x = cexp (-∑ i, (1 / 2 : ℂ) * (‖x i‖ : ℂ) ^ 2 + ∑ i, (0 : ℂ) * x i +
      ∑ i, (0 : ℂ) * conj (x i)) := by
  simp [gaussian, ← mul_sum, div_eq_inv_mul]

theorem integrable_gaussian : Integrable (gaussian ι) (measure ι) := by
  have h := integrable_cexp_neg_sum_mul_norm_sq_add (ι := ι) (a := fun _ ↦ 1 / 2)
    (fun _ ↦ by norm_num) 0 0
  simp only [Pi.zero_apply] at h
  rw [integrable_measure_iff, funext gaussian_eq_exp_sum]
  exact h

end Gaussian

/-! ### Holomorphic coordinates -/

section HolomorphicCoord

variable {ε : ι → ℤˣ}

variable (ε) in
/-- The holomorphic coordinates $`\zeta(x)`: $`\zeta(x) i` is $`\operatorname{conj}(x(i))` if
$`\varepsilon i = 1` and $`x(i)` if $`\varepsilon i = -1`. -/
def holomorphicCoord (x : ι → ℂ) : ι → ℂ := fun i ↦ if ε i = 1 then conj (x i) else x i

theorem holomorphicCoord_apply (x : ι → ℂ) (i : ι) :
    holomorphicCoord ε x i = if ε i = 1 then conj (x i) else x i := (rfl)

@[simp]
theorem holomorphicCoord_apply_of_eq_one {x : ι → ℂ} {i : ι} (h : ε i = 1) :
    holomorphicCoord ε x i = conj (x i) := by
  simp [holomorphicCoord_apply, h]

@[simp]
theorem holomorphicCoord_apply_of_eq_neg_one {x : ι → ℂ} {i : ι} (h : ε i = -1) :
    holomorphicCoord ε x i = x i := by
  simp [holomorphicCoord_apply, h]

@[fun_prop]
theorem continuous_holomorphicCoord : Continuous (holomorphicCoord (ι := ι) ε) :=
  continuous_pi fun i ↦ by simp only [holomorphicCoord]; split_ifs <;> fun_prop

theorem holomorphicCoord_sub (x y : ι → ℂ) :
    holomorphicCoord ε (x - y) = holomorphicCoord ε x - holomorphicCoord ε y := by
  ext i
  simp only [holomorphicCoord, Pi.sub_apply]
  split_ifs <;> simp

@[simp]
theorem norm_holomorphicCoord_apply (x : ι → ℂ) (i : ι) : ‖holomorphicCoord ε x i‖ = ‖x i‖ := by
  simp only [holomorphicCoord]
  split_ifs <;> simp

@[simp]
theorem holomorphicCoord_holomorphicCoord (x : ι → ℂ) :
    holomorphicCoord ε (holomorphicCoord ε x) = x := by
  ext i
  simp only [holomorphicCoord]
  split_ifs <;> simp

/-- The holomorphic coordinates $`\zeta` are a measurable embedding, being a measurable involution.
-/
theorem measurableEmbedding_holomorphicCoord :
    MeasurableEmbedding (holomorphicCoord (ι := ι) ε) :=
  have hm : Measurable (holomorphicCoord (ι := ι) ε) := .of_eval fun i ↦ by
    simp_rw [holomorphicCoord_apply]
    split_ifs
    · exact Complex.continuous_conj.measurable.comp (measurable_pi_apply i)
    · exact measurable_pi_apply i
  (MeasurableEquiv.ofInvolutive _ holomorphicCoord_holomorphicCoord hm).measurableEmbedding

end HolomorphicCoord

section FiniteCoordinates

variable [Fintype ι] {ε : ι → ℤˣ}

/-- The holomorphic coordinates $`\zeta` preserve the measure $`\pi^{-|\iota|} dx`: on each
coordinate $`\zeta` is the identity or the complex conjugation, a linear isometry of $`\mathbb{C}`.
-/
theorem measurePreserving_holomorphicCoord :
    MeasurePreserving (holomorphicCoord ε) (measure ι) (measure ι) := by
  -- `ζ` acts coordinatewise, so it is a product of measure-preserving maps of `ℂ`.
  have hζ : holomorphicCoord ε = fun (x : ι → ℂ) i ↦ if ε i = 1 then conj (x i) else x i :=
    funext fun x ↦ funext fun i ↦ holomorphicCoord_apply x i
  have h : MeasurePreserving (holomorphicCoord ε) (volume : Measure (ι → ℂ)) volume := by
    rw [hζ]
    refine volume_preserving_pi (α' := fun _ : ι ↦ ℂ) (β' := fun _ : ι ↦ ℂ)
      (f := fun i (z : ℂ) ↦ if ε i = 1 then conj z else z) fun i ↦ ?_
    split_ifs
    · exact Complex.conjLIE.measurePreserving
    · exact MeasurePreserving.id _
  rw [measure_def]
  exact h.smul_measure _

/-- The Gaussian is invariant under the holomorphic coordinates: $`e(\zeta(x)) = e(x)`. -/
@[simp]
theorem gaussian_holomorphicCoord (x : ι → ℂ) :
    gaussian ι (holomorphicCoord ε x) = gaussian ι x := by
  simp [gaussian_apply]

/-- The phase $`S(v, y) = \sum_i \operatorname{conj}(\zeta(v)(i)) \zeta(y)(i)` is bounded by
$`|\iota| \|v\| \|y\|`, for the sup norms. -/
theorem norm_phase_le (v y : ι → ℂ) :
    ‖∑ i, conj (holomorphicCoord ε v i) * holomorphicCoord ε y i‖ ≤
      Fintype.card ι * ‖v‖ * ‖y‖ :=
  calc ‖∑ i, conj (holomorphicCoord ε v i) * holomorphicCoord ε y i‖
      ≤ ∑ _i : ι, ‖v‖ * ‖y‖ := (norm_sum_le _ _).trans (sum_le_sum fun i _ ↦ by
        rw [norm_mul, RCLike.norm_conj, norm_holomorphicCoord_apply, norm_holomorphicCoord_apply]
        exact mul_le_mul (norm_le_pi_norm v i) (norm_le_pi_norm y i) (norm_nonneg _)
          (norm_nonneg _))
    _ = Fintype.card ι * ‖v‖ * ‖y‖ := by simp [mul_assoc]

end FiniteCoordinates

/-! ### The reproducing kernel and the Gaussian vacuum -/

section Vacuum

variable [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ}

/-- *The reproducing kernel of the Gaussian*: with $`\zeta` the holomorphic coordinates,
$`\beta(y, x) e(x - y) = e(x) e(y) \exp\left(\sum_i \operatorname{conj}(\zeta(y)(i)) \zeta(x)(i)\right)`.
-/
theorem heisenbergDatum_mul_gaussian (x y : ι → ℂ) :
    heisenbergDatum ε y x * gaussian ι (x - y) =
      gaussian ι x * gaussian ι y *
        cexp (∑ i, conj (holomorphicCoord ε y i) * holomorphicCoord ε x i) := by
  simp only [heisenbergDatum_apply, gaussian, ← Complex.exp_add]
  congr 1
  rw [← sub_eq_zero]
  simp only [star_dotProduct_signMatrix_mulVec, sum_div, ← sum_neg_distrib, ← sum_sub_distrib,
    ← sum_add_distrib]
  refine sum_eq_zero fun i _ ↦ ?_
  simp only [holomorphicCoord, Pi.sub_apply, ← Complex.conj_mul', map_sub]
  rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h] <;> ring

/-- The integrand of the vacuum identity, as a product of the exponentials of
{name}`TauCeti.integral_cexp_reproducing`. -/
private theorem gaussian_mul_heisenbergDatum (x y z : ι → ℂ) :
    gaussian ι z * (heisenbergDatum ε z y *
        (heisenbergDatum ε (z + y) x * gaussian ι (x - (z + y)))) =
      gaussian ι y * gaussian ι x *
        cexp (∑ i, conj (holomorphicCoord ε y i) * holomorphicCoord ε x i) *
        (cexp (∑ i, -conj (holomorphicCoord ε y i) *
            (if decide (ε i = 1) then conj (z i) else z i)) *
          cexp (((1 : ℝ) : ℂ) * ∑ i, conj (if decide (ε i = 1) then conj (z i) else z i) *
            holomorphicCoord ε x i) *
          cexp (-((1 : ℝ) : ℂ) * ∑ i, (‖z i‖ : ℂ) ^ 2)) := by
  simp only [heisenbergDatum_apply, gaussian, ← Complex.exp_add]
  congr 1
  rw [← sub_eq_zero]
  simp only [star_dotProduct_signMatrix_mulVec, sum_div, ← sum_neg_distrib, ← sum_sub_distrib,
    ← sum_add_distrib, mul_sum, ofReal_one]
  refine sum_eq_zero fun i _ ↦ ?_
  simp only [holomorphicCoord, Pi.sub_apply, Pi.add_apply, ← Complex.conj_mul', map_sub, map_add]
  rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h] <;> ring

/-- The Gaussian is a vacuum for $`\beta_{\varepsilon}` and the measure $`\pi^{-|\iota|} dx`. -/
instance isVacuum_gaussian : (heisenbergDatum ε).IsVacuum (measure ι) (gaussian ι) where
  continuous := continuous_gaussian
  integrable := integrable_gaussian
  apply_zero := gaussian_zero
  apply_neg x := by simp [gaussian]
  conj_apply x := by rw [← ofReal_norm_gaussian, Complex.conj_ofReal]
  integral_mul_apply y x := by
    simp_rw [gaussian_mul_heisenbergDatum, integral_const_mul]
    rw [measure, integral_cexp_reproducing one_pos]
    simp [← Complex.exp_add, mul_assoc]

/-! ### Invariance under matrices with orthonormal columns -/

/-- The Gaussian is invariant under a matrix with orthonormal columns: $`e(A x) = e(x)` for
{lean}`A : Matrix κ ι ℂ` with {lean}`Aᴴ * A = 1`. -/
theorem gaussian_mulVec_of_conjTranspose_mul_self {κ : Type*} [Fintype κ] {A : Matrix κ ι ℂ}
    (hA : Aᴴ * A = 1) (x : ι → ℂ) : gaussian κ (A *ᵥ x) = gaussian ι x := by
  rw [gaussian_eq_exp_star_dotProduct, gaussian_eq_exp_star_dotProduct,
    ← star_dotProduct_conjTranspose_mul_mulVec, hA, one_mulVec]

/-- The Gaussian is invariant under a matrix that is unitary for the ordinary metric. -/
@[simp]
theorem gaussian_mulVec_of_mem_matrixUnitaryGroup {U : Matrix ι ι ℂ}
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) (x : ι → ℂ) : gaussian ι (U *ᵥ x) = gaussian ι x :=
  gaussian_mulVec_of_conjTranspose_mul_self
    (by rw [← star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff'.1 hU) x

/-- A matrix with orthonormal columns between index sets of the same size carries the Fock measure
to the Fock measure: $`x \mapsto A x` is measure preserving for {lean}`A : Matrix κ ι ℂ` with
{lean}`Aᴴ * A = 1` and $`|\kappa| = |\iota|`. -/
theorem measurePreserving_mulVec_of_conjTranspose_mul_self {κ : Type*} [Fintype κ]
    {A : Matrix κ ι ℂ} (hA : Aᴴ * A = 1) (h_card : Fintype.card κ = Fintype.card ι) :
    MeasurePreserving (A *ᵥ ·) (measure ι) (measure κ) := by
  classical
  have h_right : A * Aᴴ = 1 := (mul_eq_one_comm_of_card_eq _ _ _ h_card.symm).1 hA
  let φ : (ι → ℂ) ≃ₜ+ (κ → ℂ) :=
    { toFun := (A *ᵥ ·)
      invFun := (Aᴴ *ᵥ ·)
      left_inv y := by simp only [mulVec_mulVec, hA, one_mulVec]
      right_inv y := by simp only [mulVec_mulVec, h_right, one_mulVec]
      map_add' := mulVec_add _
      continuous_toFun := continuous_const.matrix_mulVec continuous_id
      continuous_invFun := continuous_const.matrix_mulVec continuous_id }
  exact ReproducingModel.measurePreserving_of_vacuum (φ := φ) (β := heisenbergDatum (1 : κ → ℤˣ))
    (β' := heisenbergDatum (1 : ι → ℤˣ)) (e := gaussian κ) (e' := gaussian ι) _ _
    (gaussian_mulVec_of_conjTranspose_mul_self hA)

end Vacuum

/-! ### Principal blocks indexed by sign -/

section Blocks

variable {ε : ι → ℤˣ}

variable (ε) in
/-- The block $`u_{--}` of a square matrix on the indices of sign $`-1`. -/
def negBlock (u : Matrix ι ι ℂ) : Matrix {i // ε i = -1} {i // ε i = -1} ℂ :=
  u.submatrix Subtype.val Subtype.val

@[simp]
theorem negBlock_apply (u : Matrix ι ι ℂ) (i j : {i // ε i = -1}) : negBlock ε u i j = u i j :=
  (rfl)

variable (ε) in
/-- The block $`u_{++}` of a square matrix on the indices of sign other than $`-1`, that is, of
sign $`1`. -/
def posBlock (u : Matrix ι ι ℂ) : Matrix {i // ε i ≠ -1} {i // ε i ≠ -1} ℂ :=
  u.submatrix Subtype.val Subtype.val

@[simp]
theorem posBlock_apply (u : Matrix ι ι ℂ) (i j : {i // ε i ≠ -1}) : posBlock ε u i j = u i j :=
  (rfl)

variable (ε) in
/-- The block $`u_{--}` of a positive definite matrix is positive definite, being a principal
submatrix. -/
theorem posDef_negBlock {u : Matrix ι ι ℂ} (hu : u.PosDef) : (negBlock ε u).PosDef :=
  hu.submatrix Subtype.val_injective

variable (ε) in
/-- The block $`u_{++}` of a positive definite matrix is positive definite, being a principal
submatrix. -/
theorem posDef_posBlock {u : Matrix ι ι ℂ} (hu : u.PosDef) : (posBlock ε u).PosDef :=
  hu.submatrix Subtype.val_injective

end Blocks

variable [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ}

/-- Reindexing a matrix along {lean}`e` and the signs along {lean}`e` does not change the
determinant of the block on the indices of sign $`-1`. -/
theorem det_negBlock_submatrix {κ : Type*} [Fintype κ] [DecidableEq κ] (e : ι ≃ κ)
    (u : Matrix ι ι ℂ) :
    (negBlock (ε ∘ e.symm) (u.submatrix e.symm e.symm)).det = (negBlock ε u).det := by
  have h_block : negBlock (ε ∘ e.symm) (u.submatrix e.symm e.symm) =
      (negBlock ε u).submatrix (e.symm.subtypeEquiv fun _ ↦ Iff.rfl)
        (e.symm.subtypeEquiv fun _ ↦ Iff.rfl) := by
    ext i j
    simp
  rw [h_block, det_submatrix_equiv_self]

/-- The block on the indices of sign $`-1` of a block-diagonal matrix $`\operatorname{diag}(A, D)`,
for the concatenated signs, has determinant $`\det A_{--} \cdot \det D_{--}`. -/
theorem det_negBlock_fromBlocks {κ : Type*} [Fintype κ] [DecidableEq κ] {ε' : κ → ℤˣ}
    (A : Matrix ι ι ℂ) (D : Matrix κ κ ℂ) :
    (negBlock (Sum.elim ε ε') (fromBlocks A 0 0 D)).det =
      (negBlock ε A).det * (negBlock ε' D).det := by
  -- The indices of sign `-1` of `ι ⊕ κ` are those of `ι` followed by those of `κ`.
  have h_block : negBlock (Sum.elim ε ε') (fromBlocks A 0 0 D) =
      (fromBlocks (negBlock ε A) 0 0 (negBlock ε' D)).submatrix Equiv.subtypeSum
        Equiv.subtypeSum := by
    ext ⟨i | i, hi⟩ ⟨j | j, hj⟩ <;> rfl
  rw [h_block]
  exact (det_submatrix_equiv_self _ _).trans (det_fromBlocks_zero₂₁ _ _ _)

/-- The inverse of a signed unitary matrix is $`J g^{H} J`, where
$`J = \operatorname{signMatrix}(\varepsilon)`. -/
theorem val_inv_unitaryGroup (g : unitaryGroup ε) :
    (((g⁻¹ : unitaryGroup ε) : GL ι ℂ) : Matrix ι ι ℂ) =
      signMatrix ε * ((g : GL ι ℂ) : Matrix ι ι ℂ)ᴴ * signMatrix ε := by
  rw [Subgroup.coe_inv, val_inv_of_mem_unitaryGroupOf isUnit_signMatrix g.property, inv_signMatrix,
    star_eq_conjTranspose]

/-- The negative block of $`g^{-1}` is the conjugate transpose of that of {lean}`g`, for
$`g \in U(\varepsilon)`. -/
theorem negBlock_inv (g : unitaryGroup ε) :
    negBlock ε (((g⁻¹ : unitaryGroup ε) : GL ι ℂ) : Matrix ι ι ℂ) =
      (negBlock ε ((g : GL ι ℂ) : Matrix ι ι ℂ))ᴴ := by
  rw [val_inv_unitaryGroup]
  ext i j
  simp [negBlock, signMatrix, diagonal_mul, mul_diagonal, i.property, j.property]

theorem continuous_negBlock_det :
    Continuous fun g : unitaryGroup ε ↦ (negBlock ε ((g : GL ι ℂ) : Matrix ι ι ℂ)).det :=
  ((Units.continuous_val.comp continuous_subtypeVal).matrix_submatrix _ _).matrix_det

theorem measurePreserving_smul (g : unitaryGroup ε) :
    MeasurePreserving (g • · : (ι → ℂ) → ι → ℂ) (measure ι) (measure ι) := by
  simpa only [smul_def] using
    unitaryGroupOf.measurePreserving_mulVec isUnit_signMatrix g (measure ι)

/-! ### The multiplier -/

variable (ε) in
/-- The multiplier $`\Delta_{\infty}(u) = \operatorname{conj}(\det u_{--})` of $`U(\varepsilon)` for
$`\beta_{\varepsilon}` and $`\pi^{-|\iota|} dx`. -/
def multiplier : (heisenbergDatum ε).Multiplier (measure ι) (unitaryGroup ε) where
  toFun g := conj (negBlock ε ((g : GL ι ℂ) : Matrix ι ι ℂ)).det
  apply_smul_smul g x y := by
    simp only [heisenbergDatum_apply, smul_def,
      (mem_unitaryGroupOf_iff_forall_dotProduct.mp g.property)]
  measurePreserving_smul := measurePreserving_smul
  continuous_toFun := Complex.continuous_conj.comp continuous_negBlock_det
  map_one' := by simp [negBlock, submatrix_one _ Subtype.val_injective]
  map_inv' g := by rw [negBlock_inv, det_conjTranspose, Complex.star_def]

theorem multiplier_apply (g : unitaryGroup ε) :
    multiplier ε g = conj (negBlock ε ((g : GL ι ℂ) : Matrix ι ι ℂ)).det := (rfl)

open scoped Matrix.Norms.L2Operator in
/-- $`|\Delta_{\infty}(u)| \le \|u\|^{|\iota|}` for the operator norm of the standard hermitian
norm. -/
theorem norm_multiplier_le (g : unitaryGroup ε) :
    ‖multiplier ε g‖ ≤ ‖((g : GL ι ℂ) : Matrix ι ι ℂ)‖ ^ Fintype.card ι := by
  rw [multiplier_apply, RCLike.norm_conj]
  refine (Matrix.norm_det_le_l2_opNorm_pow _).trans ?_
  calc ‖negBlock ε ((g : GL ι ℂ) : Matrix ι ι ℂ)‖ ^ Fintype.card {i // ε i = -1}
      ≤ ‖((g : GL ι ℂ) : Matrix ι ι ℂ)‖ ^ Fintype.card {i // ε i = -1} :=
        pow_le_pow_left₀ (norm_nonneg _)
          (l2_opNorm_submatrix_le _ Subtype.val_injective Subtype.val_injective) _
    _ ≤ ‖((g : GL ι ℂ) : Matrix ι ι ℂ)‖ ^ Fintype.card ι := by
      cases isEmpty_or_nonempty ι
      · simp
      · exact pow_le_pow_right₀
          (one_le_norm_val_of_mem_unitaryGroupOf signMatrix_mem_unitary g.property)
          (Fintype.card_subtype_le _)

/-! ### The cocycle is trivial -/

variable (ε) in
/-- The projection $`P_+` onto the coordinates of sign $`1`. -/
private def posProj : Matrix ι ι ℂ := diagonal fun i ↦ if ε i = 1 then 1 else 0

section
omit [Fintype ι]

private theorem signMatrix_eq_posProj_sub : signMatrix ε = posProj ε - (1 - posProj ε) := by
  rw [signMatrix, posProj, ← diagonal_one, diagonal_sub, diagonal_sub]
  congr 1
  funext i
  rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]

private theorem conjTranspose_posProj : (posProj ε)ᴴ = posProj ε := by
  simp [posProj]

end

private theorem posProj_mul_posProj : posProj ε * posProj ε = posProj ε := by
  simp [posProj]

variable (ε) in
/-- $`P_+ + P_- x`, for the projections $`P_+` and $`P_- = 1 - P_+` onto the coordinates of sign
$`1` and $`-1`. -/
private def posProjAdd (x : Matrix ι ι ℂ) : Matrix ι ι ℂ := posProj ε + (1 - posProj ε) * x

/-- The determinant of $`P_+ + P_- x` is the minor of {lean}`x` on the indices of sign $`-1`. -/
private theorem det_posProjAdd (x : Matrix ι ι ℂ) : (posProjAdd ε x).det = (negBlock ε x).det := by
  let e := Equiv.sumCompl fun i ↦ ε i = -1
  have h_pos (i : {i // ¬ ε i = -1}) : ε i = 1 := (Int.units_eq_one_or _).resolve_right i.property
  have h_blocks : (posProjAdd ε x).submatrix e e =
      fromBlocks (negBlock ε x) (x.submatrix Subtype.val Subtype.val) 0 1 := by
    ext (i | i) (j | j)
    · simp [e, posProjAdd, negBlock, posProj, sub_mul, diagonal_mul, diagonal_apply, i.property]
    · simp [e, posProjAdd, posProj, sub_mul, diagonal_mul, diagonal_apply, i.property]
    · have h_ne : (i : ι) ≠ j := fun h ↦ i.property (h ▸ j.property)
      simp [e, posProjAdd, posProj, sub_mul, diagonal_mul, h_pos, h_ne]
    · simp [e, posProjAdd, posProj, sub_mul, diagonal_mul, diagonal_apply, Matrix.one_apply, h_pos,
        Subtype.ext_iff]
  rw [← det_submatrix_equiv_self e, h_blocks, det_fromBlocks_zero₂₁, det_one, mul_one]

/-- $`\operatorname{conj}(\det(P_+ + P_-(x))) = \Delta_{\infty}(x)`. -/
private theorem conj_det_posProjAdd (x : unitaryGroup ε) :
    conj (posProjAdd ε ((x : GL ι ℂ) : Matrix ι ι ℂ)).det = multiplier ε x := by
  rw [det_posProjAdd, multiplier_apply]

/-- $`\det (P_+ + P_- x^{-1}) = \Delta_{\infty}(x)`. -/
private theorem det_posProjAdd_inv (x : unitaryGroup ε) :
    (posProjAdd ε (((x⁻¹ : unitaryGroup ε) : GL ι ℂ) : Matrix ι ι ℂ)).det = multiplier ε x := by
  rw [det_posProjAdd, negBlock_inv, det_conjTranspose, multiplier_apply, Complex.star_def]

variable (ε) in
/-- The matrix $`A = \tfrac{1}{2} (J^* J + (1, 1 + \varepsilon; 1 - \varepsilon, 1))`,
$`J = \operatorname{diag}(h, g(h))`, of the Gaussian on $`(\iota \to \mathbb{C})^2` whose integral
is the cocycle of $`\Delta_{\infty}` at $`(g, h)`. -/
private def cocycleMatrix (g h : unitaryGroup ε) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
  (2⁻¹ : ℂ) • ((fromBlocks ((h : GL ι ℂ) : Matrix ι ι ℂ) 0 0
      (((g * h : unitaryGroup ε) : GL ι ℂ) : Matrix ι ι ℂ))ᴴ *
      fromBlocks ((h : GL ι ℂ) : Matrix ι ι ℂ) 0 0
        (((g * h : unitaryGroup ε) : GL ι ℂ) : Matrix ι ι ℂ) +
      fromBlocks 1 (1 + signMatrix ε) (1 - signMatrix ε) 1)

/-- For $`u \in U(\varepsilon)`, $`\tfrac{1}{2} (u^* u + 1) = P_+ + u^* P_- u`, as
$`u^* (P_+ - P_-) u = P_+ - P_-`.
-/
private theorem two_inv_smul_conjTranspose_mul_add_one (u : unitaryGroup ε) :
    (2⁻¹ : ℂ) • ((((u : GL ι ℂ) : Matrix ι ι ℂ))ᴴ * ((u : GL ι ℂ) : Matrix ι ι ℂ) + 1) =
      posProj ε +
        (((u : GL ι ℂ) : Matrix ι ι ℂ))ᴴ * (1 - posProj ε) * ((u : GL ι ℂ) : Matrix ι ι ℂ) := by
  have hu := mem_unitaryGroupOf_iff.mp u.property
  rw [star_eq_conjTranspose, signMatrix_eq_posProj_sub] at hu
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one] at hu ⊢
  linear_combination (norm := module) (2⁻¹ : ℂ) • hu

/-- For $`u \in U(\varepsilon)`, $`\tfrac{1}{2} (u^* u + 1) = P_- + u^* P_+ u`, as
$`u^* (P_+ - P_-) u = P_+ - P_-`.
-/
private theorem two_inv_smul_conjTranspose_mul_add_one' (u : unitaryGroup ε) :
    (2⁻¹ : ℂ) • ((((u : GL ι ℂ) : Matrix ι ι ℂ))ᴴ * ((u : GL ι ℂ) : Matrix ι ι ℂ) + 1) =
      (1 - posProj ε) +
        (((u : GL ι ℂ) : Matrix ι ι ℂ))ᴴ * posProj ε * ((u : GL ι ℂ) : Matrix ι ι ℂ) := by
  have hu := mem_unitaryGroupOf_iff.mp u.property
  rw [star_eq_conjTranspose, signMatrix_eq_posProj_sub] at hu
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one] at hu ⊢
  linear_combination (norm := module) (-2⁻¹ : ℂ) • hu

/-- The blocks of the cocycle matrix, by the unitarity of {lean}`h` and $`k = g h`:
$`A = (P_+ + h^* P_- h, P_+; P_-, P_- + k^* P_+ k)`. -/
private theorem cocycleMatrix_eq_fromBlocks (g h : unitaryGroup ε) :
    cocycleMatrix ε g h = fromBlocks
      (posProj ε +
        (((h : GL ι ℂ) : Matrix ι ι ℂ))ᴴ * (1 - posProj ε) * ((h : GL ι ℂ) : Matrix ι ι ℂ))
      (posProj ε) (1 - posProj ε)
      ((1 - posProj ε) + (((g * h : unitaryGroup ε) : GL ι ℂ) : Matrix ι ι ℂ)ᴴ * posProj ε *
        (((g * h : unitaryGroup ε) : GL ι ℂ) : Matrix ι ι ℂ)) := by
  rw [← two_inv_smul_conjTranspose_mul_add_one, ← two_inv_smul_conjTranspose_mul_add_one',
    cocycleMatrix, fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_add, fromBlocks_smul,
    signMatrix_eq_posProj_sub]
  simp only [conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  congr 1 <;> module

/-- The cocycle matrix factors as $`X^* M Y` with $`T x = P_+ + P_- x`, $`k = g h` and
$`X = (T(h), P_-; 0, T(k^{-1}) k)`, $`M = (P_+, -P_-; 1, 1)`,
$`Y = (1, 1; -T(h), -T(h) + T(g^{-1}) k)`: indeed $`M Y = (T(h), P_+; P_- (1 - h), P_- + P_+ k)`. -/
private theorem cocycleMatrix_eq_mul (g h : unitaryGroup ε) :
    cocycleMatrix ε g h =
      (fromBlocks (posProjAdd ε ((h : GL ι ℂ) : Matrix ι ι ℂ)) (1 - posProj ε) 0
          (posProjAdd ε ((((g * h)⁻¹ : unitaryGroup ε) : GL ι ℂ) : Matrix ι ι ℂ) *
            (((g * h : unitaryGroup ε) : GL ι ℂ) : Matrix ι ι ℂ)))ᴴ *
        fromBlocks (posProj ε) (posProj ε - 1) 1 1 *
        fromBlocks 1 1 (-posProjAdd ε ((h : GL ι ℂ) : Matrix ι ι ℂ))
          (-posProjAdd ε ((h : GL ι ℂ) : Matrix ι ι ℂ) +
            posProjAdd ε (((g⁻¹ : unitaryGroup ε) : GL ι ℂ) : Matrix ι ι ℂ) *
              (((g * h : unitaryGroup ε) : GL ι ℂ) : Matrix ι ι ℂ)) := by
  have hPP (x : Matrix ι ι ℂ) : posProj ε * (posProj ε * x) = posProj ε * x := by
    rw [← Matrix.mul_assoc, posProj_mul_posProj]
  have hGK : (((g⁻¹ : unitaryGroup ε) : GL ι ℂ) : Matrix ι ι ℂ) *
      (((g * h : unitaryGroup ε) : GL ι ℂ) : Matrix ι ι ℂ) = ((h : GL ι ℂ) : Matrix ι ι ℂ) := by
    rw [← Units.val_mul, ← Subgroup.coe_mul, inv_mul_cancel_left]
  have hKK : ((((g * h : unitaryGroup ε) : GL ι ℂ) : Matrix ι ι ℂ))ᴴ *
      (((((g * h)⁻¹ : unitaryGroup ε) : GL ι ℂ) : Matrix ι ι ℂ))ᴴ = 1 := by
    rw [← conjTranspose_mul, ← Units.val_mul, ← Subgroup.coe_mul, inv_mul_cancel]
    simp
  rw [cocycleMatrix_eq_fromBlocks, fromBlocks_conjTranspose, fromBlocks_multiply,
    fromBlocks_multiply]
  simp only [posProjAdd, conjTranspose_add, conjTranspose_mul, conjTranspose_sub, conjTranspose_one,
    conjTranspose_zero, conjTranspose_posProj, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.zero_mul, Matrix.mul_neg,
    Matrix.mul_assoc, hPP, hGK, hKK, posProj_mul_posProj]
  congr 1 <;> abel

/-- The determinant of the cocycle matrix is
$`\Delta_{\infty}(g) \Delta_{\infty}(h) \Delta_{\infty}((g h)^{-1})`. -/
private theorem det_cocycleMatrix (g h : unitaryGroup ε) :
    (cocycleMatrix ε g h).det = multiplier ε g * multiplier ε h * multiplier ε (g * h)⁻¹ := by
  set k : unitaryGroup ε := g * h
  have h_det_k : conj (((k : GL ι ℂ) : Matrix ι ι ℂ)).det * (((k : GL ι ℂ) : Matrix ι ι ℂ)).det =
      1 := by
    rw [conj_mul', norm_det_eq_one_of_mem_unitaryGroupOf isUnit_signMatrix k.property]
    simp
  have h_middle : posProj ε - (posProj ε - 1) * 1 = 1 := by simp
  rw [cocycleMatrix_eq_mul, det_mul, det_mul, det_conjTranspose, det_fromBlocks_zero₂₁,
    det_fromBlocks_one₂₂, det_fromBlocks_one₁₁, h_middle, Matrix.mul_one, sub_neg_eq_add,
    neg_add_cancel_comm, det_one, det_mul, det_mul, Complex.star_def, map_mul, map_mul,
    conj_det_posProjAdd, conj_det_posProjAdd, det_posProjAdd_inv]
  linear_combination (multiplier ε g * multiplier ε h * multiplier ε k⁻¹) * h_det_k

/-- The quadratic form of the Gaussian integrand of the cocycle is strictly accretive. -/
private theorem isStrictlyAccretive_cocycleMatrix (g h : unitaryGroup ε) :
    (cocycleMatrix ε g h).IsStrictlyAccretive := by
  set J : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ := fromBlocks ((h : GL ι ℂ) : Matrix ι ι ℂ) 0 0
    (((g * h : unitaryGroup ε) : GL ι ℂ) : Matrix ι ι ℂ)
  set C : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ := fromBlocks 1 1 0 0
  have h_add : cocycleMatrix ε g h + (cocycleMatrix ε g h)ᴴ = Jᴴ * J + Cᴴ * C := by
    simp only [cocycleMatrix, J, C, conjTranspose_smul, conjTranspose_add, conjTranspose_mul,
      conjTranspose_conjTranspose, fromBlocks_conjTranspose, conjTranspose_one, conjTranspose_zero,
      conjTranspose_sub, conjTranspose_signMatrix, fromBlocks_multiply, fromBlocks_add,
      fromBlocks_smul, star_inv₀, star_ofNat, Matrix.mul_one, Matrix.mul_zero,
      Matrix.zero_mul, add_zero, zero_add, fromBlocks_inj]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> module
  rw [isStrictlyAccretive_iff_posDef, h_add]
  refine (PosDef.conjTranspose_mul_self J ?_).add_posSemidef (posSemidef_conjTranspose_mul_self C)
  rw [mulVec_injective_iff_isUnit, isUnit_iff_isUnit_det]
  simpa [J, det_fromBlocks_zero₂₁] using
    ⟨(isUnits_det_units (h : GL ι ℂ)).ne_zero, (isUnits_det_units (g : GL ι ℂ)).ne_zero,
      (isUnits_det_units (h : GL ι ℂ)).ne_zero⟩

/-- The integrand of the cocycle is the Gaussian $`\exp(-z^*(A, z))` of $`z = (x, y)`. -/
private theorem cocycle_integrand (g h : unitaryGroup ε) (x y : ι → ℂ) :
    gaussian ι (h • x) * gaussian ι ((g * h) • y) * heisenbergDatum ε x y * gaussian ι (x + y) =
      cexp (-(star (Sum.elim x y) ⬝ᵥ cocycleMatrix ε g h *ᵥ (Sum.elim x y - 0))) := by
  simp only [gaussian_eq_exp_star_dotProduct, heisenbergDatum_apply, smul_def, ← Complex.exp_add]
  congr 1
  simp only [cocycleMatrix, sub_zero, fromBlocks_conjTranspose, fromBlocks_multiply,
    Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, conjTranspose_zero, fromBlocks_add,
    smul_mulVec, fromBlocks_mulVec, Function.star_sumElim, sumElim_dotProduct_sumElim, add_mulVec,
    sub_mulVec, one_mulVec, dotProduct_add, dotProduct_sub, dotProduct_smul, star_add,
    add_dotProduct, Sum.elim_comp_inl, Sum.elim_comp_inr, star_dotProduct_conjTranspose_mul_mulVec,
    smul_eq_mul]
  ring

/-- *The cocycle of $`\Delta_{\infty}` is trivial*: for $`g, h \in U(\varepsilon)`,
$`\Delta_{\infty}(g) \Delta_{\infty}(h) \Delta_{\infty}((gh)^{-1}) \iint e(hx) e(ghy) \beta_{\varepsilon}(x, y) e(x + y) \, d\mu(x) \, d\mu(y) = 1`.
-/
theorem cocycle_multiplier (g h : unitaryGroup ε) :
    (multiplier ε).cocycle (gaussian ι) g h = 1 := by
  set A := cocycleMatrix ε g h
  have hA : A.IsStrictlyAccretive := isStrictlyAccretive_cocycleMatrix g h
  have h_det : A.det = multiplier ε g * multiplier ε h * multiplier ε (g * h)⁻¹ :=
    det_cocycleMatrix g h
  have h_gauss := integral_cexp_neg_star_dotProduct_mulVec hA 0
  -- Write the Gaussian integral over `ι ⊕ ι → ℂ` as an iterated integral.
  have h_int : Integrable (fun z : ι ⊕ ι → ℂ ↦ cexp (-(star z ⬝ᵥ A *ᵥ (z - 0)))) :=
    .of_integral_ne_zero (by
      rw [h_gauss]
      exact mul_ne_zero (by simp [Real.pi_ne_zero]) (inv_ne_zero hA.det_ne_zero))
  have h_mp := volume_measurePreserving_sumPiEquivProdPi_symm fun _ : ι ⊕ ι ↦ ℂ
  have h_symm (x y : ι → ℂ) :
      (MeasurableEquiv.sumPiEquivProdPi fun _ : ι ⊕ ι ↦ ℂ).symm (x, y) = Sum.elim x y := by
    ext (i | i) <;> rfl
  have h_int' : Integrable (fun p ↦ cexp (-(star ((MeasurableEquiv.sumPiEquivProdPi
      fun _ : ι ⊕ ι ↦ ℂ).symm p) ⬝ᵥ A *ᵥ ((MeasurableEquiv.sumPiEquivProdPi
        fun _ : ι ⊕ ι ↦ ℂ).symm p - 0)))) (volume.prod volume) :=
    (h_mp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr h_int
  rw [← h_mp.integral_comp', Measure.volume_eq_prod, integral_prod _ h_int'] at h_gauss
  simp only [h_symm] at h_gauss
  rw [HeisenbergDatum.Multiplier.cocycle_def]
  simp_rw [cocycle_integrand, measure_def, integral_smul_measure]
  rw [integral_smul, h_gauss, ← h_det, ENNReal.toReal_ofReal (by positivity), Fintype.card_sum]
  have hd := hA.det_ne_zero
  generalize A.det = d at hd ⊢
  simp only [Complex.real_smul, ofReal_pow, ofReal_div, ofReal_one]
  field_simp
  rw [one_div, inv_pow, inv_pow, ← pow_mul, ← mul_two]
  exact inv_mul_cancel₀ (pow_ne_zero _ (by exact_mod_cast Real.pi_ne_zero))

/-- $`\Delta_{\infty}(g) \ne 0` for $`g \in U(\varepsilon)`, since the cocycle of $`\Delta_{\infty}`
is trivial. -/
theorem multiplier_ne_zero (g : unitaryGroup ε) : multiplier ε g ≠ 0 := by
  intro hzero
  have h := cocycle_multiplier (ε := ε) g 1
  simp [HeisenbergDatum.Multiplier.cocycle_def, hzero] at h

/-! ### The Fock space and the Weil representation -/

variable (ε) in
/-- The _Fock space_ $`\mathcal{F}(\varepsilon) = M(\beta_{\varepsilon}, e)`: the integrable
functions on $`\iota \to \mathbb{C}` reproduced by twisted convolution with the Gaussian, with the
$`L^1` norm for $`\pi^{-|\iota|} dx`. -/
abbrev FockSpace : Type _ := ReproducingModel (heisenbergDatum ε) (measure ι) (gaussian ι)

variable (ε) in
/-- The _Weil representation_ $`\omega_{\varepsilon}` of $`U(\varepsilon)` on the Fock space, the
Weil representation of the multiplier $`\Delta_{\infty}`, whose cocycle is trivial. It preserves
$`\langle \cdot, \cdot \rangle` ({name}`TauCeti.ReproducingModel.innerSL_weilRep`) and moves the
Heisenberg operators ({name}`TauCeti.ReproducingModel.weilRep_heisenbergRep`). -/
abbrev weilRep : unitaryGroup ε →* FockSpace ε →L[ℂ] FockSpace ε :=
  ReproducingModel.weilRep (gaussian ι) (multiplier ε) cocycle_multiplier

open scoped Matrix.Norms.L2Operator in
/-- $`\|\omega_{\varepsilon}(u)\| \le \|e\| \|u\|^{|\iota|}` for the operator norm of the standard
hermitian norm. -/
theorem norm_weilRep_le (g : unitaryGroup ε) :
    ‖weilRep ε g‖ ≤ ‖(ReproducingModel.vacuum : FockSpace ε)‖ *
        ‖((g : GL ι ℂ) : Matrix ι ι ℂ)‖ ^ Fintype.card ι :=
  (ReproducingModel.norm_weilRep_le _ _ _).trans
    (mul_le_mul_of_nonneg_left (norm_multiplier_le g) (norm_nonneg _))

/-- The Weil representation of $`U(\varepsilon)` is jointly continuous. -/
theorem continuous_weilRep :
    Continuous fun p : unitaryGroup ε × FockSpace ε ↦ weilRep ε p.1 p.2 :=
  ReproducingModel.continuous_weilRep _ _

/-- The overlap of $`\omega_{\varepsilon}(u) e` with the vacuum is the inverse of the determinant of
the block $`u_{--}` of {lean}`u` on the coordinates of sign $`-1`. -/
@[simp]
theorem weilRep_vacuum_apply_zero (u : unitaryGroup ε) :
    weilRep ε u ReproducingModel.vacuum 0 = (negBlock ε ((u : GL ι ℂ) : Matrix ι ι ℂ)).det⁻¹ := by
  have h := ReproducingModel.conj_mul_weilRep_vacuum_apply_zero (multiplier ε) u
    cocycle_multiplier
  rw [multiplier_apply, conj_conj] at h
  exact eq_inv_of_mul_eq_one_right h

end TauCeti.Fock
