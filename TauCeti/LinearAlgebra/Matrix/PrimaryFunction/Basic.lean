/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import TauCeti.LinearAlgebra.Matrix.JordanBlock.Polynomial
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.Algebra.Ring.Action.ConjAct
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import TauCeti.LinearAlgebra.HermiteInterpolation
import TauCeti.LinearAlgebra.Matrix.Transpose
import scripts.DocRoles

set_option doc.verso true

/-!
# The primary matrix function

A function on the spectrum of a square matrix $`A` is given by a _jet_
$`\operatorname{jet} : K \to \mathbb{N} \to K`, where $`\operatorname{jet}(\mu, j)` stands for the
value $`f^{(j)}(\mu)` of the $`j`-th derivative of a scalar function $`f` at $`\mu`. A polynomial
$`r` is a _Hermite interpolant_ of the jet on the spectrum of $`A`
({forward}`TauCeti.IsHermiteInterpolant`) when $`r^{(j)}(\mu) = \operatorname{jet}(\mu, j)` at every
eigenvalue $`\mu` and every $`j` below the index $`\operatorname{jordanIndex}(A, \mu)`, the
multiplicity of $`\mu` in the minimal polynomial. The _primary matrix function_
{forward}`TauCeti.primaryFunction` applied to $`A` and the jet is $`r(A)` for such an interpolant.

Over a field of characteristic zero an interpolant always exists, by Hermite interpolation
({forward}`TauCeti.exists_isHermiteInterpolant`). Over an algebraically closed field of
characteristic zero, $`p(A) = q(A)` holds exactly when $`p` and $`q` have the same derivatives below
the index at every eigenvalue ({name}`TauCeti.aeval_eq_aeval_iff_eval_iterate_derivative_eq`). Hence
every interpolant gives the same matrix, and the primary function depends on the jet only through
its values below the index on the spectrum.

The primary function is a polynomial in $`A`, so it commutes with everything that commutes with
$`A`, and it is transported along algebra isomorphisms of matrix algebras, such as similarity and
reindexing, and along transposition. Over an algebraically closed field of characteristic zero, it
is linear in the jet, its spectrum is the image of the spectrum of $`A` under
$`\mu \mapsto \operatorname{jet}(\mu, 0)`, and the resolvent $`(\zeta - A)^{-1}` is the primary
function of the jet of $`z \mapsto (\zeta - z)^{-1}`.

## Main definitions

* {forward}`TauCeti.IsHermiteInterpolant` applied to $`A`, the jet and $`r`: $`r` interpolates
  $`\operatorname{jet}` on the spectrum of $`A`, up to the index.
* $`\operatorname{primaryFunction}(A, \operatorname{jet})`: the primary matrix function, $`r(A)` for
  an interpolant $`r`.

## Main results

* {forward}`TauCeti.exists_isHermiteInterpolant`: over a field of characteristic zero, every jet has
  an interpolant.
* {forward}`TauCeti.commute_primaryFunction`, {forward}`TauCeti.primaryFunction_conj`,
  {forward}`TauCeti.primaryFunction_transpose`: commutation, similarity and transposition.

Over an algebraically closed field of characteristic zero:

* {forward}`TauCeti.primaryFunction_eq_aeval`: every interpolant $`r` gives
  $`\operatorname{primaryFunction}(A, \operatorname{jet}) = r(A)`, and
  {forward}`TauCeti.aeval_eq_primaryFunction_iff` is the converse.
* {forward}`TauCeti.primaryFunction_eq_iff`: two jets give the same primary function exactly when
  they agree at every eigenvalue below the index.
* {forward}`TauCeti.primaryFunctionLinearMap`: the primary function is linear in the jet
  ({forward}`TauCeti.primaryFunction_add`, {forward}`TauCeti.primaryFunction_smul`,
  {forward}`TauCeti.primaryFunction_sum`), and {forward}`TauCeti.primaryFunction_eq_sum_smul`
  expands it in the primary functions of the jets with a single nonzero value.
* {forward}`TauCeti.inv_smul_one_sub_eq_primaryFunction`: the resolvent $`(\zeta - A)^{-1}` is the
  primary function of the jet of $`z \mapsto (\zeta - z)^{-1}`.
* {forward}`TauCeti.spectrum_primaryFunction`: spectral mapping.

## References

* N. J. Higham, _Functions of Matrices: Theory and Computation_, SIAM, 2008, Def. 1.4 and
  Remark 1.5, pp. 5–6; Thm. 1.13, pp. 10–11; Thm. 1.14, p. 11.
-/

public section

open Matrix Polynomial

namespace TauCeti

variable {R K n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

section CommRing

variable [CommRing R]

/-- The polynomial {lean}`r` is a _Hermite interpolant_ of the jet {lean}`jet` on the spectrum of
{lean}`A`: at every eigenvalue $`\mu` of {lean}`A`, its derivatives of order below the index
$`\operatorname{jordanIndex}(A, \mu)` are the values $`\operatorname{jet}(\mu, j)`. -/
def IsHermiteInterpolant (A : Matrix n n R) (jet : R → ℕ → R) (r : R[X]) : Prop :=
  ∀ μ ∈ spectrum R A, ∀ j < jordanIndex A μ, (derivative^[j] r).eval μ = jet μ j

/-- Unfolds {name}`TauCeti.IsHermiteInterpolant`. -/
theorem isHermiteInterpolant_iff {A : Matrix n n R} {jet : R → ℕ → R} {r : R[X]} :
    IsHermiteInterpolant A jet r ↔
      ∀ μ ∈ spectrum R A, ∀ j < jordanIndex A μ, (derivative^[j] r).eval μ = jet μ j :=
  Iff.rfl

/-- The derivatives of a Hermite interpolant below the index at an eigenvalue are given by the
jet. -/
theorem IsHermiteInterpolant.eval_iterate_derivative {A : Matrix n n R} {jet : R → ℕ → R}
    {r : R[X]} (hr : IsHermiteInterpolant A jet r) {μ : R} (hμ : μ ∈ spectrum R A) {j : ℕ}
    (hj : j < jordanIndex A μ) : (derivative^[j] r).eval μ = jet μ j :=
  hr μ hμ j hj

/-- The sum of Hermite interpolants of two jets is a Hermite interpolant of the sum of the jets. -/
theorem IsHermiteInterpolant.add {A : Matrix n n R} {jet jet' : R → ℕ → R} {r r' : R[X]}
    (hr : IsHermiteInterpolant A jet r) (hr' : IsHermiteInterpolant A jet' r') :
    IsHermiteInterpolant A (jet + jet') (r + r') := fun μ hμ j hj ↦ by
  rw [iterate_map_add, eval_add, hr μ hμ j hj, hr' μ hμ j hj, Pi.add_apply, Pi.add_apply]

/-- A scalar multiple of a Hermite interpolant of a jet is a Hermite interpolant of the same
multiple of the jet. -/
theorem IsHermiteInterpolant.smul {A : Matrix n n R} {jet : R → ℕ → R} {r : R[X]}
    (hr : IsHermiteInterpolant A jet r) (c : R) : IsHermiteInterpolant A (c • jet) (c • r) :=
  fun μ hμ j hj ↦ by
    rw [iterate_derivative_smul, eval_smul, hr μ hμ j hj, Pi.smul_apply, Pi.smul_apply]

/-- The _primary matrix function_ $`f(A)` of the jet {lean}`jet`, where
$`\operatorname{jet}(\mu, j)` stands for the $`j`-th derivative $`f^{(j)}(\mu)`: the value $`r(A)`
of a Hermite interpolant $`r` of the jet on the spectrum of {lean}`A`. Over a field of
characteristic zero an interpolant exists ({forward}`TauCeti.exists_isHermiteInterpolant`), so the
fallback value $`0` is never used there, and over an algebraically closed such field every
interpolant gives the same matrix ({forward}`TauCeti.primaryFunction_eq_aeval`). -/
noncomputable def primaryFunction (A : Matrix n n R) (jet : R → ℕ → R) : Matrix n n R :=
  open Classical in
  if h : ∃ r, IsHermiteInterpolant A jet r then aeval A h.choose else 0

/-- If {lean}`A` and {lean}`B` have the same Hermite interpolants for {lean}`jet`, their primary
functions are the values at {lean}`A` and {lean}`B` of one polynomial. -/
private theorem exists_primaryFunction_eq_aeval_and_eq_aeval {A : Matrix n n R}
    {B : Matrix m m R} {jet : R → ℕ → R}
    (h : ∀ r, IsHermiteInterpolant A jet r ↔ IsHermiteInterpolant B jet r) :
    ∃ r : R[X], primaryFunction A jet = aeval A r ∧ primaryFunction B jet = aeval B r := by
  have key : ∀ (P Q : R[X] → Prop), P = Q → ∀ (hP : ∃ r, P r) (hQ : ∃ r, Q r),
      hP.choose = hQ.choose := by
    rintro P Q rfl _ _
    rfl
  have hPQ := funext fun r ↦ propext (h r)
  by_cases hA : ∃ r, IsHermiteInterpolant A jet r
  · have hB : ∃ r, IsHermiteInterpolant B jet r := hPQ ▸ hA
    refine ⟨hA.choose, dite_eq_left hA, ?_⟩
    rw [primaryFunction, dite_eq_left hB, key _ _ hPQ hA hB]
  · have hB : ¬∃ r, IsHermiteInterpolant B jet r := hPQ ▸ hA
    exact ⟨0, by rw [primaryFunction, dite_eq_right hA, map_zero],
      by rw [primaryFunction, dite_eq_right hB, map_zero]⟩

/-- *Commutation.* Every matrix commuting with {lean}`A` commutes with the primary function of
{lean}`A`, which is a polynomial in {lean}`A`. -/
theorem commute_primaryFunction {A X : Matrix n n R} (h : Commute X A) (jet : R → ℕ → R) :
    Commute X (primaryFunction A jet) := by
  rw [primaryFunction]
  split_ifs
  · exact Algebra.commute_of_mem_adjoin_singleton_of_commute
      (aeval_mem_adjoin_singleton R _) h
  · exact Commute.zero_right X

/-- The primary function of {lean}`A` commutes with {lean}`A`. -/
theorem commute_primaryFunction_self (A : Matrix n n R) (jet : R → ℕ → R) :
    Commute A (primaryFunction A jet) :=
  commute_primaryFunction (Commute.refl A) jet

end CommRing

section Field

variable [Field K]

/-- A Hermite interpolant on the spectrum of {lean}`A` is one on the spectrum of every {lean}`B`
whose minimal polynomial divides that of {lean}`A`. -/
theorem IsHermiteInterpolant.of_minpoly_dvd {A : Matrix n n K} {B : Matrix m m K}
    {jet : K → ℕ → K} {r : K[X]} (hr : IsHermiteInterpolant A jet r)
    (h : minpoly K B ∣ minpoly K A) : IsHermiteInterpolant B jet r := fun μ hμ j hj ↦ by
  have hle := jordanIndex_le_of_minpoly_dvd h μ
  exact hr μ ((jordanIndex_pos_iff A μ).1 (((jordanIndex_pos_iff B μ).2 hμ).trans_le hle)) j
    (hj.trans_le hle)

/-- Matrices with the same minimal polynomial have the same Hermite interpolants. -/
theorem isHermiteInterpolant_congr_minpoly {A : Matrix n n K} {B : Matrix m m K}
    (h : minpoly K A = minpoly K B) (jet : K → ℕ → K) (r : K[X]) :
    IsHermiteInterpolant A jet r ↔ IsHermiteInterpolant B jet r :=
  ⟨fun hr ↦ hr.of_minpoly_dvd (dvd_of_eq h.symm), fun hr ↦ hr.of_minpoly_dvd (dvd_of_eq h)⟩

/-- The primary function is transported along algebra isomorphisms between matrix algebras. -/
theorem primaryFunction_algEquiv (e : Matrix n n K ≃ₐ[K] Matrix m m K) (A : Matrix n n K)
    (jet : K → ℕ → K) : primaryFunction (e A) jet = e (primaryFunction A jet) := by
  obtain ⟨r, h₁, h₂⟩ := exists_primaryFunction_eq_aeval_and_eq_aeval
    (isHermiteInterpolant_congr_minpoly (minpoly.algEquiv_eq e A) jet)
  rw [h₁, h₂, aeval_algEquiv, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]

/-- *Similarity.* $`f(Z A Z^{-1}) = Z f(A) Z^{-1}` for invertible {lean}`Z`. -/
theorem primaryFunction_conj (A : Matrix n n K) (jet : K → ℕ → K) {Z : Matrix n n K}
    (hZ : IsUnit Z) : primaryFunction (Z * A * Z⁻¹) jet = Z * primaryFunction A jet * Z⁻¹ := by
  obtain ⟨u, rfl⟩ := hZ
  have h (X : Matrix n n K) : MulSemiringAction.toAlgEquiv K (Matrix n n K)
      (ConjAct.toConjAct u) X = u * X * (u : Matrix n n K)⁻¹ := by
    rw [MulSemiringAction.toAlgEquiv_apply, ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct,
      coe_units_inv]
  rw [← h, primaryFunction_algEquiv, h]

/-- *Reindexing.* The primary function commutes with reindexing rows and columns along one
equivalence. -/
theorem primaryFunction_reindex (e : n ≃ m) (A : Matrix n n K) (jet : K → ℕ → K) :
    primaryFunction (reindex e e A) jet = reindex e e (primaryFunction A jet) :=
  primaryFunction_algEquiv (reindexAlgEquiv K K e) A jet

/-- *Transposition.* $`f(A^T) = f(A)^T`. -/
theorem primaryFunction_transpose (A : Matrix n n K) (jet : K → ℕ → K) :
    primaryFunction Aᵀ jet = (primaryFunction A jet)ᵀ := by
  obtain ⟨r, h₁, h₂⟩ := exists_primaryFunction_eq_aeval_and_eq_aeval
    (isHermiteInterpolant_congr_minpoly (minpoly_transpose A) jet)
  rw [h₁, h₂, aeval_transpose]

/-- *Existence of Hermite interpolants.* Over a field of characteristic zero, every jet has a
Hermite interpolant on the spectrum of {lean}`A`. -/
theorem exists_isHermiteInterpolant [CharZero K] (A : Matrix n n K) (jet : K → ℕ → K) :
    ∃ r, IsHermiteInterpolant A jet r := by
  classical
  let s := (minpoly K A).roots.toFinset
  obtain ⟨f, hf⟩ := (ordinaryHermiteJet_bijective_iff_of_charZero.2
    fun (i j : s) hij _ _ h ↦ hij (Subtype.ext h)).2 fun μ (j : Fin (jordanIndex A μ)) ↦ jet μ j
  refine ⟨f, fun μ hμ j hj ↦ ?_⟩
  have hμs : μ ∈ s := by
    have hm := minpoly.ne_zero (Matrix.isIntegral A)
    rw [Multiset.mem_toFinset, mem_roots hm, ← rootMultiplicity_pos hm, ← jordanIndex_def]
    exact (jordanIndex_pos_iff A μ).2 hμ
  rw [← ordinaryHermiteJet_apply Subtype.val (fun μ : s ↦ jordanIndex A μ) f ⟨μ, hμs⟩ ⟨j, hj⟩, hf]

section IsAlgClosed

variable [IsAlgClosed K] [CharZero K]

/-- *Independence of the interpolant.* Every Hermite interpolant {lean}`r` of the jet on the
spectrum of {lean}`A` gives the primary function:
$`\operatorname{primaryFunction}(A, \operatorname{jet}) = r(A)`. -/
theorem primaryFunction_eq_aeval {A : Matrix n n K} {jet : K → ℕ → K} {r : K[X]}
    (hr : IsHermiteInterpolant A jet r) : primaryFunction A jet = aeval A r := by
  have h : ∃ r, IsHermiteInterpolant A jet r := ⟨r, hr⟩
  rw [primaryFunction, dite_eq_left h, aeval_eq_aeval_iff_eval_iterate_derivative_eq]
  intro μ hμ j hj
  rw [h.choose_spec μ hμ j hj, hr μ hμ j hj]

/-- A polynomial evaluates at {lean}`A` to the primary function of a jet exactly when it is a
Hermite interpolant of the jet on the spectrum of {lean}`A`. -/
theorem aeval_eq_primaryFunction_iff {A : Matrix n n K} {jet : K → ℕ → K} {r : K[X]} :
    aeval A r = primaryFunction A jet ↔ IsHermiteInterpolant A jet r := by
  refine ⟨fun h ↦ ?_, fun hr ↦ (primaryFunction_eq_aeval hr).symm⟩
  obtain ⟨r₀, hr₀⟩ := exists_isHermiteInterpolant A jet
  rw [primaryFunction_eq_aeval hr₀, aeval_eq_aeval_iff_eval_iterate_derivative_eq] at h
  intro μ hμ j hj
  rw [h μ hμ j hj, hr₀ μ hμ j hj]

/-- *Dependence on the jet below the index.* Two jets give the same primary function exactly
when they agree at every eigenvalue of {lean}`A` in all orders below the index. -/
theorem primaryFunction_eq_iff {A : Matrix n n K} {jet jet' : K → ℕ → K} :
    primaryFunction A jet = primaryFunction A jet' ↔
      ∀ μ ∈ spectrum K A, ∀ j < jordanIndex A μ, jet μ j = jet' μ j := by
  obtain ⟨r, hr⟩ := exists_isHermiteInterpolant A jet
  obtain ⟨r', hr'⟩ := exists_isHermiteInterpolant A jet'
  rw [primaryFunction_eq_aeval hr, primaryFunction_eq_aeval hr',
    aeval_eq_aeval_iff_eval_iterate_derivative_eq]
  refine forall₂_congr fun μ hμ ↦ forall₂_congr fun j hj ↦ ?_
  rw [hr μ hμ j hj, hr' μ hμ j hj]

/-- The primary function is additive in the jet. -/
@[simp]
theorem primaryFunction_add (A : Matrix n n K) (jet jet' : K → ℕ → K) :
    primaryFunction A (jet + jet') = primaryFunction A jet + primaryFunction A jet' := by
  obtain ⟨r, hr⟩ := exists_isHermiteInterpolant A jet
  obtain ⟨r', hr'⟩ := exists_isHermiteInterpolant A jet'
  rw [primaryFunction_eq_aeval (hr.add hr'), primaryFunction_eq_aeval hr,
    primaryFunction_eq_aeval hr', map_add]

/-- The primary function commutes with scalar multiplication of the jet. -/
@[simp]
theorem primaryFunction_smul (A : Matrix n n K) (c : K) (jet : K → ℕ → K) :
    primaryFunction A (c • jet) = c • primaryFunction A jet := by
  obtain ⟨r, hr⟩ := exists_isHermiteInterpolant A jet
  rw [primaryFunction_eq_aeval (hr.smul c), primaryFunction_eq_aeval hr, map_smul]

/-- The primary function $`\operatorname{jet} \mapsto f(A)` of {lean}`A`, as a {lean}`K`-linear map
in the jet. -/
noncomputable def primaryFunctionLinearMap (A : Matrix n n K) :
    (K → ℕ → K) →ₗ[K] Matrix n n K where
  toFun := primaryFunction A
  map_add' := primaryFunction_add A
  map_smul' := primaryFunction_smul A

/-- The linear map {lean}`primaryFunctionLinearMap A` sends a jet to its primary function. -/
@[simp]
theorem primaryFunctionLinearMap_apply (A : Matrix n n K) (jet : K → ℕ → K) :
    primaryFunctionLinearMap A jet = primaryFunction A jet := (rfl)

/-- The primary function of the zero jet is $`0`. -/
@[simp]
theorem primaryFunction_zero (A : Matrix n n K) : primaryFunction A 0 = 0 :=
  map_zero (primaryFunctionLinearMap A)

/-- The primary function of the negative of a jet is the negative of its primary function. -/
@[simp]
theorem primaryFunction_neg (A : Matrix n n K) (jet : K → ℕ → K) :
    primaryFunction A (-jet) = -primaryFunction A jet :=
  map_neg (primaryFunctionLinearMap A) jet

/-- The primary function is subtractive in the jet. -/
@[simp]
theorem primaryFunction_sub (A : Matrix n n K) (jet jet' : K → ℕ → K) :
    primaryFunction A (jet - jet') = primaryFunction A jet - primaryFunction A jet' :=
  map_sub (primaryFunctionLinearMap A) jet jet'

/-- The primary function of a finite sum of jets is the sum of their primary functions. -/
@[simp]
theorem primaryFunction_sum {ι : Type*} (A : Matrix n n K) (s : Finset ι)
    (jet : ι → K → ℕ → K) :
    primaryFunction A (∑ i ∈ s, jet i) = ∑ i ∈ s, primaryFunction A (jet i) :=
  map_sum (primaryFunctionLinearMap A) jet s

/-- *Expansion in the Hermite basis.* The primary function of a jet is the linear combination, with
coefficients the values $`\operatorname{jet}(\mu, j)` at the eigenvalues $`\mu` in the orders $`j`
below the index, of the primary functions of the jets
{lean}`fun (μ : K) (j : ℕ) => (Pi.single μ (Pi.single j 1) : K → ℕ → K)`, which have the single
nonzero value $`1`, in order $`j` at $`\mu`. The eigenvalues may be enumerated by any finite set
{lean}`s` containing the spectrum, since the index vanishes off the spectrum. -/
theorem primaryFunction_eq_sum_smul [DecidableEq K] (A : Matrix n n K) (jet : K → ℕ → K)
    {s : Finset K} (hs : spectrum K A ⊆ s) :
    primaryFunction A jet = ∑ μ ∈ s, ∑ j ∈ Finset.range (jordanIndex A μ),
      jet μ j • primaryFunction A (Pi.single μ (Pi.single j 1)) := by
  simp_rw [← primaryFunction_smul, ← primaryFunction_sum]
  refine primaryFunction_eq_iff.2 fun ν hν i hi ↦ ?_
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single_of_mem ν (hs hν) fun μ _ hμ ↦ by simp [Ne.symm hμ],
    Finset.sum_eq_single_of_mem i (Finset.mem_range.2 hi) fun j _ hj ↦ by
      simp [Ne.symm hj]]
  simp

/-- *The resolvent as a primary function.* For {lean}`ζ` outside the spectrum of {lean}`A`, the
resolvent $`(\zeta - A)^{-1}` is the primary function of the jet
$`\mu \mapsto j \mapsto j! / (\zeta - \mu)^{j + 1}` of the function $`z \mapsto (\zeta - z)^{-1}`.
-/
theorem inv_smul_one_sub_eq_primaryFunction (A : Matrix n n K) {ζ : K} (hζ : ζ ∉ spectrum K A) :
    (ζ • (1 : Matrix n n K) - A)⁻¹ =
      primaryFunction A fun μ j ↦ (j.factorial : K) / (ζ - μ) ^ (j + 1) := by
  obtain ⟨r, hr⟩ := exists_isHermiteInterpolant A fun μ j ↦ (j.factorial : K) / (ζ - μ) ^ (j + 1)
  rw [primaryFunction_eq_aeval hr]
  refine inv_eq_left_inv ?_
  -- `r(z) (ζ - z) - 1` has vanishing derivatives below the index at every eigenvalue.
  have h : aeval A (r * (C ζ - X)) = aeval A (1 : K[X]) := by
    refine aeval_eq_aeval_iff_eval_iterate_derivative_eq.2 fun μ hμ j hj ↦ ?_
    have hne : ζ - μ ≠ 0 := sub_ne_zero.2 fun h ↦ hζ (h ▸ hμ)
    rw [mul_sub, mul_comm r, iterate_derivative_sub, iterate_derivative_C_mul,
      iterate_derivative_mul_X]
    simp only [eval_sub, eval_add, eval_mul, eval_C, eval_X, eval_smul]
    rw [hr μ hμ j hj]
    rcases j with _ | j
    · simp only [Nat.factorial_zero, Nat.cast_one, zero_add, pow_one, zero_nsmul, add_zero,
        Function.iterate_zero, id_eq, eval_one]
      field_simp
    · simp only [hr μ hμ j (by omega), Nat.factorial_succ, Nat.cast_mul, add_tsub_cancel_right,
        nsmul_eq_mul, iterate_derivative_one j.succ_pos, eval_zero]
      field_simp
      ring
  simpa [Algebra.algebraMap_eq_smul_one, mul_sub] using h

/-- The primary function of the jet of a polynomial {lean}`p` is $`p(A)`. -/
@[simp]
theorem primaryFunction_eval_iterate_derivative (A : Matrix n n K) (p : K[X]) :
    primaryFunction A (fun μ j ↦ (derivative^[j] p).eval μ) = aeval A p :=
  primaryFunction_eq_aeval fun _ _ _ _ ↦ rfl

/-- *Spectral mapping.* The spectrum of the primary function is the image of the spectrum of
{lean}`A` under $`\mu \mapsto \operatorname{jet}(\mu, 0)`. -/
theorem spectrum_primaryFunction (A : Matrix n n K) (jet : K → ℕ → K) :
    spectrum K (primaryFunction A jet) = (fun μ ↦ jet μ 0) '' spectrum K A := by
  obtain ⟨r, hr⟩ := exists_isHermiteInterpolant A jet
  rcases subsingleton_or_nontrivial (Matrix n n K) with _ | _
  · simp [spectrum.of_subsingleton]
  rw [primaryFunction_eq_aeval hr, spectrum.map_polynomial_aeval_of_nonempty A r
    (spectrum.nonempty_of_isAlgClosed_of_finiteDimensional K A)]
  refine Set.image_congr fun μ hμ ↦ ?_
  simpa using hr μ hμ 0 ((jordanIndex_pos_iff A μ).2 hμ)

end IsAlgClosed

end Field

end TauCeti
