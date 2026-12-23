/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.ComplexLinearPart
public import TauCeti.Analysis.HeisenbergModel.Fock.DualPair.Basic
public import TauCeti.Analysis.HeisenbergModel.Fock.PolynomialVector
public import TauCeti.RingTheory.MvPolynomial.LinearSubst
import TauCeti.LinearAlgebra.Matrix.Charpoly.Inverse
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary
import TauCeti.RepresentationTheory.DiscreteSeries.MaximalCompact
import TauCeti.RingTheory.MvPolynomial.Finrank
import scripts.DocRoles

set_option doc.verso true

/-!
# The sign-block action on polynomial Fock vectors

A signed unitary matrix that does not mix the two signs is unitary for the ordinary metric. Its Weil
action on polynomial Fock vectors is thus inverse substitution in the holomorphic coordinates, times
the vacuum multiplier. In particular it preserves the finite-dimensional subspace of vectors of any
fixed homogeneous degree, also for the determinant-twisted matrix action. These subspaces are used
in compact stabilizer averaging for theta integrals, as in the source's lemma on the vanishing of
centre coefficients that are not represented in lsernau/grh-lean (commit 72fead1,
[New/Determinant/Exchange/NegativeIndices.lean][NegativeIndices]).

For a pair $`(g, h)` of signed unitary matrices that do not mix their signs, the determinant-twisted
pair action on matrix Fock space ({name}`TauCeti.Fock.pairWeil`) sends the polynomial vector $`v_P`
to $`c \cdot v_{P'}`, where $`c` is a product of powers of the determinants of the sign blocks of
$`g` and $`h` and $`P'` is an explicit linear substitution of $`P`
({forward}`TauCeti.Fock.pairWeil_polyVector_of_signBlocks`).

## Attribution

{forward}`TauCeti.Fock.multiplier_pairHom_of_signBlocks` and
{forward}`TauCeti.Fock.pairWeil_polyVector_of_signBlocks` are adapted from the source's lemma
computing the real multiplier of an element of the block diagonal algebra, the source's lemma
computing the real Weil action of an element of the block diagonal algebra on polynomial vectors and
the source's lemma computing the real pair Weil action on polynomial vectors in
[src/Lib/Weil/DualPair/WeilAction.lean][WeilAction] of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit
[bc0e48a9c6][riemannhypothesis-bc0e48a], Apache 2.0; it descends from
https://github.com/lsernau/grh-lean). There the multiplier of the pair is computed through the
inverse of the Kronecker product; here it is the determinant of the negative block of a Kronecker
product whose right factor does not mix signs
({name}`TauCeti.Fock.det_negBlock_kronecker_of_signBlocks`), and the action of a single element that
does not mix signs is {forward}`TauCeti.Fock.weilRep_polyVector_of_signBlocks`. The source splits
determinants into sign blocks with the source's lemma writing a determinant as a product of
principal minors; here this is Mathlib's {name}`Matrix.BlockTriangular.det_fintype`.

## References

For the polynomial Fock model and the classical compact Weil action, see:

* M. Kashiwara, M. Vergne, _On the Segal–Shale–Weil representations and harmonic polynomials_,
  Invent. Math. 44 (1978), 1–48.
* R. Howe, _Transcending classical invariant theory_, J. Amer. Math. Soc. 2 (1989), 535–552.

[WeilAction]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/DualPair/WeilAction.lean
[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
[NegativeIndices]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Exchange/NegativeIndices.lean
-/

public section

open Matrix MvPolynomial
open scoped ComplexConjugate MatrixGroups Kronecker

namespace TauCeti.Fock

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ}

omit [DecidableEq ι] in
/-- In Fock coordinates a sign-block matrix acts complex linearly: conjugate the positive
block and keep the negative block. -/
theorem holomorphicCoord_mulVec_of_signBlocks (A : Matrix ι ι ℂ)
    (hA : ∀ i j, ε i ≠ ε j → A i j = 0) (x : ι → ℂ) :
    holomorphicCoord ε (A *ᵥ x) =
      complexLinearPart ε (A.map (starRingEnd ℂ)) *ᵥ holomorphicCoord ε x := by
  ext i
  rcases Int.units_eq_one_or (ε i) with hi | hi
  · simp only [holomorphicCoord_apply_of_eq_one hi, mulVec, dotProduct, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases Int.units_eq_one_or (ε j) with hj | hj
    · simp [hi, hj]
    · have hne : ε i ≠ ε j := by simp [hi, hj]
      simp [hne, hA i j hne]
  · simp only [holomorphicCoord_apply_of_eq_neg_one hi, mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases Int.units_eq_one_or (ε j) with hj | hj
    · have hne : ε i ≠ ε j := by simp [hi, hj]
      simp [hne, hA i j hne]
    · simp [hi, hj]

/-- The Weil operator of an element preserving the two sign blocks acts on polynomials by
inverse linear substitution and the vacuum multiplier. -/
theorem weilRep_polyVector_of_signBlocks (g : unitaryGroup ε)
    (hg : ∀ i j, ε i ≠ ε j → ((g : GL ι ℂ) : Matrix ι ι ℂ) i j = 0)
    (P : MvPolynomial ι ℂ) :
    weilRep ε g (polyVector ε P) =
      polyVector ε (multiplier ε g • linearSubst
        (complexLinearPart ε ((((g⁻¹ : unitaryGroup ε) : GL ι ℂ) : Matrix ι ι ℂ).map
          (starRingEnd ℂ))) P) := by
  have hk : (g : GL ι ℂ) ∈ maxCompact ε :=
    (mem_maxCompact_iff_mem_blockDiagonalSubalgebra ε g.property).2
      (mem_blockDiagonalSubalgebra_iff_apply_eq_zero.2 hg)
  have hkInv : ((g⁻¹ : unitaryGroup ε) : GL ι ℂ) ∈ maxCompact ε :=
    (maxCompact ε).inv_mem hk
  have hInvBlocks := mem_blockDiagonalSubalgebra_iff_apply_eq_zero.1
    ((mem_maxCompact_iff_mem_blockDiagonalSubalgebra ε (g⁻¹ : unitaryGroup ε).property).1 hkInv)
  have hgauss (u : unitaryGroup ε) (hu : (u : GL ι ℂ) ∈ maxCompact ε) (x : ι → ℂ) :
      gaussian ι (u • x) = gaussian ι x := by
    rw [smul_def]
    exact gaussian_mulVec_of_mem_matrixUnitaryGroup
      (mem_unitarySubgroup_GL_iff_mem_unitaryGroup.1 ((mem_maxCompact_iff ε).1 hu).2) x
  let A : Matrix ι ι ℂ := ((g⁻¹ : unitaryGroup ε) : GL ι ℂ)
  ext x
  calc
    weilRep ε g (polyVector ε P) x = multiplier ε g * polyVector ε P (g⁻¹ • x) :=
      ReproducingModel.weilRep_apply_of_vacuum (multiplier ε) g x (polyVector ε P)
        cocycle_multiplier (hgauss g hk)
    _ = multiplier ε g * (eval (holomorphicCoord ε (g⁻¹ • x)) P * gaussian ι x) := by
      rw [polyVector_apply, hgauss _ hkInv]
    _ = polyVector ε (multiplier ε g •
          linearSubst (complexLinearPart ε (A.map (starRingEnd ℂ))) P) x := by
      rw [smul_def, holomorphicCoord_mulVec_of_signBlocks A hInvBlocks]
      simp only [polyVector_apply, smul_eval, eval_linearSubst, mul_assoc]

variable (ε) in
/-- The subspace of Fock vectors whose polynomial is homogeneous of degree {lean}`d`. -/
noncomputable def homogeneousPolyVectors (d : ℕ) : Submodule ℂ (FockSpace ε) :=
  (homogeneousSubmodule ι ℂ d).map (polyVector ε)

/-- The homogeneous Fock subspace is the image of the corresponding polynomial subspace. -/
theorem homogeneousPolyVectors_def (d : ℕ) :
    homogeneousPolyVectors ε d = (homogeneousSubmodule ι ℂ d).map (polyVector ε) := (rfl)

/-- Membership means that the vector is the image of a homogeneous polynomial of degree {lean}`d`.
-/
theorem mem_homogeneousPolyVectors_iff {d : ℕ} {v : FockSpace ε} :
    v ∈ homogeneousPolyVectors ε d ↔ ∃ P : MvPolynomial ι ℂ, P.IsHomogeneous d ∧
      polyVector ε P = v := by
  simp [homogeneousPolyVectors_def, Submodule.mem_map]

/-- A polynomial vector belongs to the homogeneous subspace exactly at its polynomial degree
(or at every degree for the zero polynomial). -/
@[simp] theorem polyVector_mem_homogeneousPolyVectors_iff (P : MvPolynomial ι ℂ) (d : ℕ) :
    polyVector ε P ∈ homogeneousPolyVectors ε d ↔ P.IsHomogeneous d := by
  rw [mem_homogeneousPolyVectors_iff]
  constructor
  · rintro ⟨Q, hQ, hQP⟩
    exact polyVector_injective hQP ▸ hQ
  · exact fun hP ↦ ⟨P, hP, rfl⟩

/-- The homogeneous polynomial subspace in the Fock model is finite-dimensional. -/
instance (d : ℕ) : FiniteDimensional ℂ (homogeneousPolyVectors ε d) := by
  rw [homogeneousPolyVectors_def]
  infer_instance

/-- The homogeneous polynomial subspace is stable under every Weil operator preserving the
sign blocks. -/
theorem weilRep_mem_homogeneousPolyVectors_of_signBlocks (g : unitaryGroup ε)
    (hg : ∀ i j, ε i ≠ ε j → ((g : GL ι ℂ) : Matrix ι ι ℂ) i j = 0)
    {d : ℕ} {v : FockSpace ε} (hv : v ∈ homogeneousPolyVectors ε d) :
    weilRep ε g v ∈ homogeneousPolyVectors ε d := by
  obtain ⟨P, hP, rfl⟩ := mem_homogeneousPolyVectors_iff.mp hv
  rw [weilRep_polyVector_of_signBlocks g hg, polyVector_mem_homogeneousPolyVectors_iff]
  exact (homogeneousSubmodule ι ℂ d).smul_mem _ (hP.linearSubst _)

/-! ### Sign blocks -/

/-- For $`g \in U(\varepsilon)` not mixing the signs of {lean}`ε`, each block $`g|_{\sigma}` of sign
{lean}`σ` is a unitary matrix, so the conjugate of its determinant is its inverse. -/
theorem conj_det_toSquareBlock_of_signBlocks (g : unitaryGroup ε)
    (hg : ∀ i j, ε i ≠ ε j → ((g : GL ι ℂ) : Matrix ι ι ℂ) i j = 0) (σ : ℤˣ) :
    conj (((g : GL ι ℂ) : Matrix ι ι ℂ).toSquareBlock ε σ).det =
      (((g : GL ι ℂ) : Matrix ι ι ℂ).toSquareBlock ε σ).det⁻¹ := by
  set G : Matrix ι ι ℂ := ((g : GL ι ℂ) : Matrix ι ι ℂ)
  have h_star : star G * G = 1 := Matrix.mem_unitaryGroup_iff'.1
    (mem_unitarySubgroup_GL_iff_mem_unitaryGroup.1 (mem_unitarySubgroup_of_signBlocks g hg))
  have h_block : (star G).toSquareBlock ε σ = (G.toSquareBlock ε σ)ᴴ := by
    ext i j
    simp
  -- The block of `star G * G = 1` is the product of the blocks, as neither factor mixes signs.
  have h_det := congrArg det (BlockTriangular.toSquareBlock_mul (A := star G)
    (fun i j hij ↦ by simp [hg j i hij.ne]) (fun i j hij ↦ hg i j hij.ne') σ)
  rw [h_star, toSquareBlock_def, toBlock_one_self, det_one, det_mul, h_block,
    det_conjTranspose] at h_det
  exact eq_inv_of_mul_eq_one_left h_det.symm

section Pair

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {ε' : κ → ℤˣ}

/-- If {lean}`g` and {lean}`h` do not mix their signs, neither does $`x \mapsto g x h^{-1}` on
matrix entries. -/
theorem pairHom_apply_eq_zero_of_signBlocks (g : unitaryGroup ε) (h : unitaryGroup ε')
    (hg : ∀ i j, ε i ≠ ε j → ((g : GL ι ℂ) : Matrix ι ι ℂ) i j = 0)
    (hh : ∀ i j, ε' i ≠ ε' j → ((h : GL κ ℂ) : Matrix κ κ ℂ) i j = 0) (i j : ι × κ)
    (hij : pairSigns ε ε' i ≠ pairSigns ε ε' j) :
    ((pairHom ε ε' (g, h) : GL (ι × κ) ℂ) : Matrix (ι × κ) (ι × κ) ℂ) i j = 0 := by
  -- `h⁻¹` does not mix the signs of `ε'` either
  have hinv : (((h : GL κ ℂ)⁻¹ : GL κ ℂ) : Matrix κ κ ℂ) ∈ blockDiagonalSubalgebra ε' := by
    simpa only [Matrix.coe_units_inv] using
      Matrix.nonsing_inv_mem (mem_blockDiagonalSubalgebra_iff_apply_eq_zero.2 hh)
  obtain ⟨i, c⟩ := i
  obtain ⟨j, c'⟩ := j
  rw [pairHom_apply]
  by_cases he : ε i = ε j
  · have hcol : ε' c ≠ ε' c' := fun he' ↦ hij (by rw [pairSigns_apply, pairSigns_apply, he, he'])
    -- the second factor is the `(c', c)` entry of `h⁻¹`
    exact mul_eq_zero_of_right _
      (mem_blockDiagonalSubalgebra_iff_apply_eq_zero.1 hinv c' c hcol.symm)
  · exact mul_eq_zero_of_left (hg i j he) _

end Pair

/-- The determinant-twisted action of a pair on matrix Fock space preserves homogeneous degree
when neither factor mixes its two signs, with arbitrary determinant twists. For $`h = 1` it is the
statement for row elements in $`U(p) \times U(q)` block form. -/
theorem pairWeil_mem_homogeneousPolyVectors_of_signBlocks
    {κ : Type*} [Fintype κ] [DecidableEq κ] {ε' : κ → ℤˣ} (γ γ' : ℤ) (g : unitaryGroup ε)
    (h : unitaryGroup ε')
    (hg : ∀ i j, ε i ≠ ε j → ((g : GL ι ℂ) : Matrix ι ι ℂ) i j = 0)
    (hh : ∀ i j, ε' i ≠ ε' j → ((h : GL κ ℂ) : Matrix κ κ ℂ) i j = 0)
    {d : ℕ} {v : FockSpace (pairSigns ε ε')} (hv : v ∈ homogeneousPolyVectors (pairSigns ε ε') d) :
    pairWeil ε ε' γ γ' (g, h) v ∈ homogeneousPolyVectors (pairSigns ε ε') d := by
  rw [pairWeil_apply]
  apply Submodule.smul_mem
  exact weilRep_mem_homogeneousPolyVectors_of_signBlocks _
    (pairHom_apply_eq_zero_of_signBlocks g h hg hh) hv

/-! ### Polynomial vectors under points that do not mix the signs -/

section PolyVector

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {ε' : κ → ℤˣ}

/-- If $`g \in U(\varepsilon)` and $`h \in U(\varepsilon')` do not mix their signs, the Fock
multiplier of $`x \mapsto g x h^{-1}` is
$`\prod_{\sigma} \det(g|_{\sigma})^{-\#\{c : \varepsilon'(c) = -\sigma\}} \cdot \det(h|_{\sigma})^{\#\{r : \varepsilon(r) = -\sigma\}}`,
where $`M|_{\sigma}` is the block of sign $`\sigma`. -/
theorem multiplier_pairHom_of_signBlocks (g : unitaryGroup ε) (h : unitaryGroup ε')
    (hg : ∀ i j, ε i ≠ ε j → ((g : GL ι ℂ) : Matrix ι ι ℂ) i j = 0)
    (hh : ∀ i j, ε' i ≠ ε' j → ((h : GL κ ℂ) : Matrix κ κ ℂ) i j = 0) :
    multiplier (pairSigns ε ε') (pairHom ε ε' (g, h)) = ∏ σ : ℤˣ,
      (((g : GL ι ℂ) : Matrix ι ι ℂ).toSquareBlock ε σ).det⁻¹ ^ Fintype.card {c // ε' c = -σ} *
        (((h : GL κ ℂ) : Matrix κ κ ℂ).toSquareBlock ε' σ).det ^ Fintype.card {r // ε r = -σ} := by
  set G : Matrix ι ι ℂ := ((g : GL ι ℂ) : Matrix ι ι ℂ)
  set H : Matrix κ κ ℂ := ((h : GL κ ℂ) : Matrix κ κ ℂ)
  have h_inv : (((h : GL κ ℂ)⁻¹ : GL κ ℂ) : Matrix κ κ ℂ)ᵀ = H.map (starRingEnd ℂ) := by
    rw [coe_inv_eq_star_of_mem_unitarySubgroup (mem_unitarySubgroup_of_signBlocks h hh)]
    ext i j
    simp [H]
  rw [multiplier_apply, pairHom_val]
  rw [h_inv, det_negBlock_kronecker_of_signBlocks ε ε' _ _
    (fun i j hij ↦ by simp [hh i j hij])]
  have h_conj (σ : ℤˣ) :
      conj ((H.map (starRingEnd ℂ)).toSquareBlock ε' σ).det = (H.toSquareBlock ε' σ).det := by
    have h_map : (H.map (starRingEnd ℂ)).toSquareBlock ε' σ =
        (starRingEnd ℂ).mapMatrix (H.toSquareBlock ε' σ) := by
      ext i j
      simp
    rw [h_map, ← RingHom.map_det, Complex.conj_conj]
  simp only [map_prod, map_mul, map_pow, conj_det_toSquareBlock_of_signBlocks g hg, h_conj,
    Finset.prod_mul_distrib]
  -- Reindex the blocks of `g` by `σ ↦ -σ`.
  congr 1
  exact Fintype.prod_equiv (Equiv.neg ℤˣ) _ _ fun σ ↦ by simp [G]

/-- If $`g \in U(\varepsilon)` and $`h \in U(\varepsilon')` do not mix their signs, the determinant
twist times the Fock multiplier of $`x \mapsto g x h^{-1}` is
$`\prod_{\sigma} \det(g|_{\sigma})^{\gamma - \#\{c : \varepsilon'(c) = -\sigma\}} \cdot \det(h|_{\sigma})^{\gamma' + \#\{r : \varepsilon(r) = -\sigma\}}`.
-/
theorem pairCharacter_mul_multiplier_pairHom_of_signBlocks (γ γ' : ℤ) (g : unitaryGroup ε)
    (h : unitaryGroup ε')
    (hg : ∀ i j, ε i ≠ ε j → ((g : GL ι ℂ) : Matrix ι ι ℂ) i j = 0)
    (hh : ∀ i j, ε' i ≠ ε' j → ((h : GL κ ℂ) : Matrix κ κ ℂ) i j = 0) :
    (pairCharacter ε ε' γ γ' (g, h) : ℂ) * multiplier (pairSigns ε ε') (pairHom ε ε' (g, h)) =
      ∏ σ : ℤˣ, (((g : GL ι ℂ) : Matrix ι ι ℂ).toSquareBlock ε σ).det ^
          (γ - Fintype.card {c // ε' c = -σ}) *
        (((h : GL κ ℂ) : Matrix κ κ ℂ).toSquareBlock ε' σ).det ^
          (γ' + Fintype.card {r // ε r = -σ}) := by
  have hG : ((g : GL ι ℂ) : Matrix ι ι ℂ).BlockTriangular ε := fun i j hij ↦ hg i j hij.ne'
  have hH : ((h : GL κ ℂ) : Matrix κ κ ℂ).BlockTriangular ε' := fun i j hij ↦ hh i j hij.ne'
  rw [multiplier_pairHom_of_signBlocks g h hg hh, pairCharacter_apply]
  simp only [Units.val_mul, Units.val_zpow_eq_zpow_val, GeneralLinearGroup.val_det_apply,
    hG.det_fintype, hH.det_fintype, ← Finset.prod_zpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun σ _ ↦ ?_
  rw [zpow_sub₀ (hG.isUnit_det_toSquareBlock (isUnits_det_units _) σ).ne_zero,
    zpow_add₀ (hH.isUnit_det_toSquareBlock (isUnits_det_units _) σ).ne_zero, zpow_natCast,
    zpow_natCast, inv_pow]
  ring

/-- If $`g \in U(\varepsilon)` and $`h \in U(\varepsilon')` do not mix their signs, the matrix of
the linear substitution by which $`x \mapsto g x h^{-1}` acts on polynomial vectors has entry
$`g_{ia} (h^{-1})_{bj}` at $`((a, b), (i, j))` if $`\varepsilon a = \varepsilon' b`, and
$`(g^{-1})_{ai} h_{jb}` otherwise. -/
theorem complexLinearPart_pairHom_inv_of_signBlocks (g : unitaryGroup ε) (h : unitaryGroup ε')
    (hg : ∀ i j, ε i ≠ ε j → ((g : GL ι ℂ) : Matrix ι ι ℂ) i j = 0)
    (hh : ∀ i j, ε' i ≠ ε' j → ((h : GL κ ℂ) : Matrix κ κ ℂ) i j = 0) :
    complexLinearPart (pairSigns ε ε')
        (((((pairHom ε ε' (g, h))⁻¹ : unitaryGroup (pairSigns ε ε')) : GL (ι × κ) ℂ) :
          Matrix (ι × κ) (ι × κ) ℂ).map (starRingEnd ℂ)) =
      Matrix.of fun a i : ι × κ ↦ if ε a.1 = ε' a.2 then
        ((g : GL ι ℂ) : Matrix ι ι ℂ) i.1 a.1 * (((h : GL κ ℂ)⁻¹ : GL κ ℂ) : Matrix κ κ ℂ) a.2 i.2
      else (((g : GL ι ℂ)⁻¹ : GL ι ℂ) : Matrix ι ι ℂ) a.1 i.1 *
        ((h : GL κ ℂ) : Matrix κ κ ℂ) i.2 a.2 := by
  have hg' := coe_inv_eq_star_of_mem_unitarySubgroup (mem_unitarySubgroup_of_signBlocks g hg)
  have hh' := coe_inv_eq_star_of_mem_unitarySubgroup (mem_unitarySubgroup_of_signBlocks h hh)
  have h_ne : (1 : ℤˣ) ≠ -1 := by decide
  ext ⟨a, b⟩ ⟨i, j⟩
  rw [← map_inv, Prod.inv_mk]
  simp only [complexLinearPart_apply, map_apply, pairHom_apply, Subgroup.coe_inv, inv_inv, hg',
    hh', star_apply, of_apply, pairSigns_apply, map_mul, Complex.conj_conj, RCLike.star_def]
  -- Compare the two sides for each of the sixteen sign patterns of `a`, `b`, `i`, `j`.
  rcases Int.units_eq_one_or (ε a) with ha | ha <;>
    rcases Int.units_eq_one_or (ε' b) with hb | hb <;>
    rcases Int.units_eq_one_or (ε i) with hi | hi <;>
    rcases Int.units_eq_one_or (ε' j) with hj | hj <;>
    simp [ha, hb, hi, hj, h_ne, h_ne.symm, hg i a, hh j b]

/-- *The action of block diagonal points on polynomial vectors.* If neither $`g \in U(\varepsilon)`
nor $`h \in U(\varepsilon')` mixes its signs, the determinant-twisted pair action sends the Fock
vector $`v_P` of a polynomial {lean}`P` in the matrix entries to $`c \cdot v_{P'}`. Here
$`c = \prod_{\sigma} \det(g|_{\sigma})^{\gamma - \#\{c : \varepsilon'(c) = -\sigma\}} \cdot \det(h|_{\sigma})^{\gamma' + \#\{r : \varepsilon(r) = -\sigma\}}`,
with $`|_{\sigma}` the block of sign $`\sigma`, and $`P'` is {lean}`P` after the substitution
$`X_{a,b} \mapsto \sum_{i,j} m_{a,b,i,j} X_{i,j}` with $`m = g_{ia} (h^{-1})_{bj}` if
$`\varepsilon a = \varepsilon' b` and $`m = (g^{-1})_{ai} h_{jb}` otherwise. -/
theorem pairWeil_polyVector_of_signBlocks (γ γ' : ℤ) (g : unitaryGroup ε) (h : unitaryGroup ε')
    (hg : ∀ i j, ε i ≠ ε j → ((g : GL ι ℂ) : Matrix ι ι ℂ) i j = 0)
    (hh : ∀ i j, ε' i ≠ ε' j → ((h : GL κ ℂ) : Matrix κ κ ℂ) i j = 0)
    (P : MvPolynomial (ι × κ) ℂ) :
    pairWeil ε ε' γ γ' (g, h) (polyVector (pairSigns ε ε') P) =
      (∏ σ : ℤˣ, (((g : GL ι ℂ) : Matrix ι ι ℂ).toSquareBlock ε σ).det ^
          (γ - Fintype.card {c // ε' c = -σ}) *
        (((h : GL κ ℂ) : Matrix κ κ ℂ).toSquareBlock ε' σ).det ^
          (γ' + Fintype.card {r // ε r = -σ})) •
      polyVector (pairSigns ε ε') (linearSubst (Matrix.of fun a i : ι × κ ↦
        if ε a.1 = ε' a.2 then
          ((g : GL ι ℂ) : Matrix ι ι ℂ) i.1 a.1 * (((h : GL κ ℂ)⁻¹ : GL κ ℂ) : Matrix κ κ ℂ) a.2 i.2
        else (((g : GL ι ℂ)⁻¹ : GL ι ℂ) : Matrix ι ι ℂ) a.1 i.1 *
          ((h : GL κ ℂ) : Matrix κ κ ℂ) i.2 a.2) P) := by
  rw [pairWeil_apply, weilRep_polyVector_of_signBlocks _
      (pairHom_apply_eq_zero_of_signBlocks g h hg hh),
    complexLinearPart_pairHom_inv_of_signBlocks g h hg hh, map_smul, smul_smul,
    pairCharacter_mul_multiplier_pairHom_of_signBlocks γ γ' g h hg hh]

end PolyVector

end TauCeti.Fock
