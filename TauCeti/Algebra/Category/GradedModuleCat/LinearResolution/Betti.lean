/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.Ext.EulerAdmissible
public import TauCeti.Algebra.Category.GradedModuleCat.LinearResolution.ProjectiveCoordinates
import scripts.DocRoles

set_option doc.verso true

/-!
# Betti Poincaré series of graded modules

Let $`A` be a graded $`k`-algebra with grading
$`\mathcal{A} : \mathbb{Z} \to \operatorname{Submodule}(k, A)`, and let $`P` be a graded projective
resolution of a graded module $`M` by finitely generated $`A`-modules. Given a Laurent basis
$`[P_i]` of the graded Grothendieck group $`K_0^{\mathrm{gr}}(\operatorname{proj} A)` of finite
graded projectives, write $`[P_n] = \sum_i \beta^n_i(q) [P_i]`. When
$`P_n \cong \bigoplus_{i,d} P_i\{d\}^{\beta^n_{i,d}}`, the coordinate $`\beta^n_i(q)` is
$`\sum_d \beta^n_{i,d} q^d` because $`[P_i\{d\}] = q^d [P_i]`. The *Betti Poincaré series* of $`P`
at $`[P_i]` is the formal power series $`\sum_n \beta^n_i(q) t^n`, recording both the homological
degree $`t` and the internal degree $`q`. For an indexed family of resolved modules, the series form
the *Betti Poincaré matrix*, with rows indexed by the projective basis and columns by the family.

Without assuming a field, {name (full := CategoryTheory.Abelian.Ext)}`Ext`,
or finite-dimensionality of $`A`:

* shifting a resolution from $`M` to $`M\{d\}`
  ({name (full := TauCeti.GradedProjectiveResolution.shiftObj)}`GradedProjectiveResolution.shiftObj`)
  multiplies every Betti Poincaré series by $`q^d`
  ({forward (full := TauCeti.GradedProjectiveResolution.bettiPoincarePowerSeries_shiftObj)}`bettiPoincarePowerSeries_shiftObj`);
* when $`\mathcal{A}` decomposes $`A`, termwise uniqueness of minimal graded projective resolutions
  ({name (full := TauCeti.GradedProjectiveResolution.IsMinimal.termObjIso)}`GradedProjectiveResolution.IsMinimal.termObjIso`)
  makes the Betti Poincaré series and matrix independent of the chosen minimal resolutions whenever
  the resolution terms have gradings bounded below — in particular automatically over a
  nonnegatively graded algebra or when terms are finite over $`k`
  ({forward (full := TauCeti.GradedProjectiveResolution.IsMinimal.bettiPoincarePowerSeries_eq)}`IsMinimal.bettiPoincarePowerSeries_eq`,
  {forward (full := TauCeti.GradedProjectiveResolution.IsMinimal.bettiPoincarePowerSeries_eq_of_nonneg)}`IsMinimal.bettiPoincarePowerSeries_eq_of_nonneg`,
  {forward (full := TauCeti.GradedProjectiveResolution.IsMinimal.bettiPoincarePowerSeries_eq_of_finite)}`IsMinimal.bettiPoincarePowerSeries_eq_of_finite`).

Over a field $`k` (with $`A` possibly infinite-dimensional over $`k`, such as $`k[x]`), let $`[P_i]`
be the basis of degree-zero idempotent projectives $`[A e_i]`. For a single index $`i` and a single
finite-dimensional degree-zero target $`N` satisfying $`\operatorname{gdim}(e_j \cdot N) = 0` for
every $`j \ne i`, the diagonal value $`\operatorname{gdim}(e_i \cdot N) = \dim_k(e_i \cdot N_0)` is
a constant Laurent polynomial, and:

* for a linear resolution with finitely generated terms (without minimality or
  {name (full := CategoryTheory.HasExt)}`HasExt`), all off-diagonal coefficients of the Betti
  Poincaré series at $`P_i` vanish whenever $`\operatorname{gdim}(e_i \cdot N) \ne 0`
  ({forward (full := TauCeti.GradedProjectiveResolution.IsLinear.coeff_coeff_bettiPoincarePowerSeries_eq_zero_of_ne)}`IsLinear.coeff_coeff_bettiPoincarePowerSeries_eq_zero_of_ne`);
* when $`P` is minimal, differentials vanish on graded maps into $`N\{j\}`, so
  $`\operatorname{Ext}^n(M, N\{j\})` is isomorphic to $`P_n \longrightarrow N\{j\}`, whose
  $`k`-dimension is the coefficient of $`q^j` in
  $`\operatorname{gdim}(e_i \cdot N) \cdot \beta^n_i(q)`. Consequently
  $`\operatorname{gdim}(e_i \cdot N)` times the Betti Poincaré series at $`P_i` is the bigraded Ext
  Poincaré power series of $`M` against $`N`
  ({forward (full := TauCeti.GradedProjectiveResolution.IsMinimal.C_smulGradedDimension_mul_bettiPoincarePowerSeries)}`IsMinimal.C_smulGradedDimension_mul_bettiPoincarePowerSeries`);
* when $`\operatorname{gdim}(e_i \cdot N) \ne 0`, every resolution has nonnegative Betti
  coefficients at $`P_i`. For a minimal resolution with bounded-below terms, vanishing of $`M` below
  degree $`c` forces vanishing strictly below $`j = c + n`, giving
  {name (full := TauCeti.Bigraded.HasEulerPowerSeries)}`Bigraded.HasEulerPowerSeries` when $`c = 0`.

For the matrix and linearity criteria, take an indexed family $`S` of finite-dimensional
degree-zero targets satisfying $`\operatorname{gdim}(e_i \cdot S_j) = 0` for $`i \ne j`:

* when $`\operatorname{gdim}(e_i \cdot S_i) = 1` for all $`i`, the transposed Betti Poincaré matrix
  of minimal resolutions of $`S` equals
  {name (full := TauCeti.bigradedExtPoincarePowerSeriesMatrix)}`bigradedExtPoincarePowerSeriesMatrix`;
* over a nonnegatively graded algebra whose degree-zero piece $`\mathcal{A} 0` is finite-dimensional
  over $`k`, if $`\operatorname{gdim}(e_i \cdot S_i) \ne 0` for every $`i`, a resolution with
  finitely generated terms is linear if and only if its Betti Poincaré series are supported on the
  diagonal $`j = n`
  ({forward (full := TauCeti.GradedProjectiveResolution.isLinear_iff_diagonal_bettiPoincarePowerSeries)}`isLinear_iff_diagonal_bettiPoincarePowerSeries`).

The resolution may be infinite. Each coefficient depends on a single term. Only statements that
mention Ext require an explicit {name (full := CategoryTheory.HasExt)}`HasExt` instance, in any
universe.

## Main definitions

* {forward}`TauCeti.GradedProjectiveResolution.bettiPoincarePowerSeries`: the Betti Poincaré series
  of a resolution at a projective basis vector.
* {forward}`TauCeti.bettiPoincarePowerSeriesMatrix`: the Betti Poincaré series of a family of
  resolutions, as a matrix.

## Main results

In the namespace {name}`TauCeti.GradedProjectiveResolution`:

* {forward (full := TauCeti.GradedProjectiveResolution.coeff_bettiPoincarePowerSeries_eq_zero_of_subsingleton)}`coeff_bettiPoincarePowerSeries_eq_zero_of_subsingleton`,
  {forward (full := TauCeti.GradedProjectiveResolution.trunc_bettiPoincarePowerSeries)}`trunc_bettiPoincarePowerSeries`,
  and
  {forward (full := TauCeti.GradedProjectiveResolution.eval_trunc_bettiPoincarePowerSeries)}`eval_trunc_bettiPoincarePowerSeries`:
  vanishing terms, polynomial truncation for finite resolutions, and evaluation at $`t = -1`.
* {forward (full := TauCeti.GradedProjectiveResolution.bettiPoincarePowerSeries_shiftObj)}`bettiPoincarePowerSeries_shiftObj`:
  regrading $`M` to $`M\{d\}` multiplies each Betti Poincaré series by $`q^d`.
* {forward (full := TauCeti.GradedProjectiveResolution.IsMinimal.bettiPoincarePowerSeries_eq)}`IsMinimal.bettiPoincarePowerSeries_eq`,
  {forward (full := TauCeti.GradedProjectiveResolution.IsMinimal.bettiPoincarePowerSeries_eq_of_nonneg)}`IsMinimal.bettiPoincarePowerSeries_eq_of_nonneg`,
  and
  {forward (full := TauCeti.GradedProjectiveResolution.IsMinimal.bettiPoincarePowerSeries_shiftObj_eq)}`IsMinimal.bettiPoincarePowerSeries_shiftObj_eq`:
  independence for bounded-below terms and shift laws via uniqueness of minimal resolutions.
* {forward (full := TauCeti.GradedProjectiveResolution.IsLinear.coeff_coeff_bettiPoincarePowerSeries_eq_zero_of_ne)}`IsLinear.coeff_coeff_bettiPoincarePowerSeries_eq_zero_of_ne`:
  Ext-free off-diagonal vanishing for a linear resolution with finitely generated terms against a
  single isolated target $`N`.
* {forward (full := TauCeti.GradedProjectiveResolution.IsMinimal.coeff_smulGradedDimension_mul_coeff_bettiPoincarePowerSeries)}`IsMinimal.coeff_smulGradedDimension_mul_coeff_bettiPoincarePowerSeries`,
  {forward (full := TauCeti.GradedProjectiveResolution.IsMinimal.C_smulGradedDimension_mul_bettiPoincarePowerSeries)}`IsMinimal.C_smulGradedDimension_mul_bettiPoincarePowerSeries`,
  and
  {forward (full := TauCeti.GradedProjectiveResolution.IsMinimal.C_finrank_mul_eulerPowerSeries)}`IsMinimal.C_finrank_mul_eulerPowerSeries`:
  scalar Betti–Ext comparisons against a single isolated target $`N` without assuming $`A` is
  finite-dimensional over $`k`.
* {forward (full := TauCeti.GradedProjectiveResolution.coeff_coeff_bettiPoincarePowerSeries_nonneg)}`coeff_coeff_bettiPoincarePowerSeries_nonneg`,
  {forward (full := TauCeti.GradedProjectiveResolution.IsMinimal.coeff_coeff_bettiPoincarePowerSeries_eq_zero_of_lt_of_bddBelow)}`IsMinimal.coeff_coeff_bettiPoincarePowerSeries_eq_zero_of_lt_of_bddBelow`,
  and
  {forward (full := TauCeti.GradedProjectiveResolution.IsMinimal.hasEulerPowerSeries_bettiPoincarePowerSeries_of_bddBelow)}`IsMinimal.hasEulerPowerSeries_bettiPoincarePowerSeries_of_bddBelow`:
  nonnegativity, lower-triangular vanishing, and
  {name (full := TauCeti.Bigraded.HasEulerPowerSeries)}`Bigraded.HasEulerPowerSeries` at $`P_i`
  detected by a target $`N` with $`\operatorname{gdim}(e_i \cdot N) \ne 0`.
* {forward (full := TauCeti.GradedProjectiveResolution.isLinear_iff_diagonal_bettiPoincarePowerSeries)}`isLinear_iff_diagonal_bettiPoincarePowerSeries`:
  diagonal-support characterization of linear resolutions without assuming minimality or simplicity
  of the targets.

In the namespace TauCeti:

* {forward (full := TauCeti.bettiPoincarePowerSeriesMatrix_eq)}`bettiPoincarePowerSeriesMatrix_eq`
  and
  {forward (full := TauCeti.bettiPoincarePowerSeriesMatrix_eq_of_nonneg)}`bettiPoincarePowerSeriesMatrix_eq_of_nonneg`:
  independence of the Betti Poincaré matrix from the chosen minimal resolutions.
* {forward (full := TauCeti.bettiPoincarePowerSeriesMatrix_transpose_eq_bigradedExtPoincarePowerSeriesMatrix)}`bettiPoincarePowerSeriesMatrix_transpose_eq_bigradedExtPoincarePowerSeriesMatrix`:
  transposed Betti–Ext matrix identity for a family $`S` with
  $`\operatorname{gdim}(e_i \cdot S_i) = 1`.
* {forward (full := TauCeti.forall_isLinear_iff_diagonal_bettiPoincarePowerSeriesMatrix)}`forall_isLinear_iff_diagonal_bettiPoincarePowerSeriesMatrix`
  and
  {forward (full := TauCeti.forall_exists_isLinear_iff_diagonal_bettiPoincarePowerSeriesMatrix)}`forall_exists_isLinear_iff_diagonal_bettiPoincarePowerSeriesMatrix`:
  diagonal-support characterizations of linear resolutions for families.

## References

* A. Beilinson, V. Ginzburg and W. Soergel, _Koszul duality patterns in representation theory_,
  Sections 1.2 and 2.11, for minimal and linear resolutions and their Poincaré series.
* D. Eisenbud, _Commutative Algebra with a View Toward Algebraic Geometry_, Section 20, for
  uniqueness of minimal projective resolutions.
* P. Webb, _A Course in Finite Group Representation Theory_, Proposition 7.4.1, for the factor
  $`\dim_k \operatorname{End}_A(S_i)` in the pairing of projective covers with simples over a
  general field.

The scalar Betti–Ext comparison and Ext-free linear off-diagonal vanishing go directly through the
Hom-coordinate API in {module}`TauCeti.Algebra.Category.GradedModuleCat.CartanMap.HomCoordinate`
({name}`TauCeti.coeff_invert_smulGradedDimension_mul_repr` and
{name}`TauCeti.smulGradedDimension_mul_repr_of_isGeneratedInDegree`), where a single isolated target
$`N` suffices. The converse uses the Hom coordinate of the universal degree quotient of each term
and graded Nakayama, independently of the differentials and the family of detecting targets.
-/

public section

noncomputable section

namespace TauCeti

open CategoryTheory CategoryTheory.Abelian LaurentPolynomial
open scoped Matrix Pointwise

universe uk uA uI uJ w

/-! ### Definition, truncation, and internal shifts -/

section Definition

variable {k : Type uk} [CommRing k] {A : Type uA} [Ring A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A} {I : Type uI}

namespace GradedProjectiveResolution

variable {M : GradedModuleCat.{uA} 𝒜}

section Series

variable (r : GradedProjectiveResolution.{uk, uA, uA, uA} 𝒜 M.grading)
  [∀ n, Module.Finite A (r.X n)]
  (bP : Module.Basis I (LaurentPolynomial ℤ)
    (LaurentK0.{uA} (gradedFiniteProjectiveModulesExactStructure 𝒜)))

/-- The *Betti Poincaré series* of a graded projective resolution $`P` by finitely generated terms
at the {lean}`i`th vector of a Laurent basis {lean}`bP` of graded projective $`K_0`: the power
series whose coefficient of $`t^n` is the {lean}`i`th coordinate of $`[P_n]`. For the basis of
indecomposable graded projectives $`P_i` and $`P_n \cong \bigoplus_{i,d} P_i\{d\}^{\beta^n_{i,d}}`,
this is $`\sum_{n,d} \beta^n_{i,d} q^d t^n`. The series is defined for any such resolution; for
minimal resolutions with bounded-below terms over a decomposed grading it depends only on the
resolved module
({forward}`TauCeti.GradedProjectiveResolution.IsMinimal.bettiPoincarePowerSeries_eq`). -/
def bettiPoincarePowerSeries (i : I) : PowerSeries (LaurentPolynomial ℤ) :=
  PowerSeries.mk fun n ↦ bP.repr (LaurentK0.of.{uA} _ (r.finiteProjectiveTerm n)) i

/-- The coefficient of $`t^n` in the Betti Poincaré series is the {lean}`i`th coordinate of
$`[P_n]`. -/
@[simp]
theorem coeff_bettiPoincarePowerSeries (i : I) (n : ℕ) :
    PowerSeries.coeff n (r.bettiPoincarePowerSeries bP i) =
      bP.repr (LaurentK0.of.{uA} _ (r.finiteProjectiveTerm n)) i := by
  simp [bettiPoincarePowerSeries]

/-- The constant term ($`n = 0`) of {lean}`r.bettiPoincarePowerSeries bP i` is the {lean}`i`th
coordinate of $`[P_0]`. -/
@[simp]
theorem constantCoeff_bettiPoincarePowerSeries (i : I) :
    PowerSeries.constantCoeff (r.bettiPoincarePowerSeries bP i) =
      bP.repr (LaurentK0.of.{uA} _ (r.finiteProjectiveTerm 0)) i := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_bettiPoincarePowerSeries]

/-- A vanishing term of a resolution contributes nothing to its Betti Poincaré series. -/
theorem coeff_bettiPoincarePowerSeries_eq_zero_of_subsingleton (i : I) {n : ℕ}
    (hn : Subsingleton (r.X n)) :
    PowerSeries.coeff n (r.bettiPoincarePowerSeries bP i) = 0 := by
  have hZ : Limits.IsZero (r.finiteProjectiveTerm n) :=
    Limits.IsZero.of_full_of_faithful_of_isZero (ObjectProperty.ι _) _
      (by simpa using GradedModuleCat.isZero_of_subsingleton (r.termObj n))
  rw [coeff_bettiPoincarePowerSeries, ← LaurentK0.ofExactK0_exactK0_of.{uA},
    ExactK0.of_eq_zero_of_isZero.{uA} hZ, map_zero, map_zero, zero_apply]

/-- *The Betti Poincaré series of a finite resolution is a polynomial.* If the terms of the
resolution vanish above homological degree {lean}`N`, its Betti Poincaré series agrees with its
truncation below $`t^{N + 1}`. -/
theorem trunc_bettiPoincarePowerSeries (i : I) {N : ℕ}
    (hN : ∀ n, N < n → Subsingleton (r.X n)) :
    (PowerSeries.trunc (N + 1) (r.bettiPoincarePowerSeries bP i) : PowerSeries _) =
      r.bettiPoincarePowerSeries bP i := by
  ext n : 1
  rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
  split_ifs with h
  · rfl
  · exact (r.coeff_bettiPoincarePowerSeries_eq_zero_of_subsingleton bP i (hN n (by omega))).symm

/-- The Betti Poincaré series truncated below $`t^{N + 1}` and evaluated at $`t = -1` is the
coordinate of the alternating class $`\sum_{n \le N} (-1)^n [P_n]` of the terms. -/
theorem eval_trunc_bettiPoincarePowerSeries (i : I) (N : ℕ) :
    (PowerSeries.trunc (N + 1) (r.bettiPoincarePowerSeries bP i)).eval (-1) =
      bP.repr (∑ n ∈ Finset.range (N + 1),
        (-1 : ℤ) ^ n • LaurentK0.of.{uA} _ (r.finiteProjectiveTerm n)) i := by
  rw [← Polynomial.eval₂_id, PowerSeries.eval₂_trunc_eq_sum_range, map_sum,
    sum_apply]
  exact Finset.sum_congr rfl fun n _ ↦ by simp [coeff_bettiPoincarePowerSeries, mul_comm]

end Series

/-- Over a finite index type, the $`t^n` coefficients of {lean}`r.bettiPoincarePowerSeries bP`
reconstruct the class $`[P_n]` in $`K_0^{\mathrm{gr}}(\operatorname{proj} A)`. -/
theorem of_finiteProjectiveTerm_eq_sum_bettiPoincarePowerSeries [Fintype I]
    (r : GradedProjectiveResolution.{uk, uA, uA, uA} 𝒜 M.grading) [∀ n, Module.Finite A (r.X n)]
    (bP : Module.Basis I (LaurentPolynomial ℤ)
      (LaurentK0.{uA} (gradedFiniteProjectiveModulesExactStructure 𝒜))) (n : ℕ) :
    LaurentK0.of.{uA} _ (r.finiteProjectiveTerm n) =
      ∑ i, PowerSeries.coeff n (r.bettiPoincarePowerSeries bP i) • bP i := by
  simp only [coeff_bettiPoincarePowerSeries, bP.sum_repr]

/-! ### Internal shifts -/

/-- If $`P_n` is graded-isomorphic to an internal shift $`P\{d\}` of a projective representing
{lean}`bP j`, the {lean}`n`th Betti coefficient at {lean}`i` is $`q^d` for $`i = j` and $`0`
otherwise. -/
theorem coeff_bettiPoincarePowerSeries_of_iso_shiftObj [DecidableEq I]
    (r : GradedProjectiveResolution.{uk, uA, uA, uA} 𝒜 M.grading) [∀ n, Module.Finite A (r.X n)]
    (bP : Module.Basis I (LaurentPolynomial ℤ)
      (LaurentK0.{uA} (gradedFiniteProjectiveModulesExactStructure 𝒜)))
    {n : ℕ} {P : (gradedFiniteProjectiveModules 𝒜).FullSubcategory} {j : I}
    (hbP : bP j = LaurentK0.of.{uA} _ P) {d : ℤ} (e : r.termObj n ≅ P.obj.shiftObj d) (i : I) :
    PowerSeries.coeff n (r.bettiPoincarePowerSeries bP i) =
      if i = j then T d else 0 := by
  have hiso : r.finiteProjectiveTerm n ≅
      ⟨P.obj.shiftObj d, gradedFiniteProjectiveModules_shiftObj P.property d⟩ :=
    (gradedFiniteProjectiveModules 𝒜).fullyFaithfulι.preimageIso
      (eqToIso (r.finiteProjectiveTerm_obj n) ≪≫ e)
  rw [coeff_bettiPoincarePowerSeries, LaurentK0.of_congr.{uA} _ hiso,
    laurentK0_projective_of_shiftObj P d, ← hbP, map_smul, bP.repr_self,
    Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_apply]

variable (r : GradedProjectiveResolution.{uk, uA, uA, uA} 𝒜 M.grading)

/-- *Internal-shift law for Betti Poincaré series*: shifting a resolution of {lean}`M` to $`M\{d\}`
multiplies each Betti Poincaré power series by $`q^d`. -/
@[simp]
theorem bettiPoincarePowerSeries_shiftObj [∀ n, Module.Finite A (r.X n)]
    (bP : Module.Basis I (LaurentPolynomial ℤ)
      (LaurentK0.{uA} (gradedFiniteProjectiveModulesExactStructure 𝒜))) (d : ℤ) (i : I) :
    (r.shiftObj d).bettiPoincarePowerSeries bP i =
      PowerSeries.C (T d) * r.bettiPoincarePowerSeries bP i := by
  ext n : 1
  rw [coeff_bettiPoincarePowerSeries, of_finiteProjectiveTerm_shiftObj, map_smul,
    smul_apply, smul_eq_mul, PowerSeries.coeff_C_mul, coeff_bettiPoincarePowerSeries]

end GradedProjectiveResolution

/-! ### Families of resolutions -/

variable {J : Type uJ} {M : J → GradedModuleCat.{uA} 𝒜}
  (r : ∀ j, GradedProjectiveResolution.{uk, uA, uA, uA} 𝒜 (M j).grading)
  [∀ j n, Module.Finite A ((r j).X n)]
  (bP : Module.Basis I (LaurentPolynomial ℤ)
    (LaurentK0.{uA} (gradedFiniteProjectiveModulesExactStructure 𝒜)))

/-- The *Betti Poincaré matrix* of a family of graded projective resolutions by finitely
generated terms: the $`(i, j)` entry is the Betti Poincaré series of the $`j`th resolution at the
$`i`th projective basis vector. Rows are indexed by the projective basis, columns by the family. -/
def bettiPoincarePowerSeriesMatrix : Matrix I J (PowerSeries (LaurentPolynomial ℤ)) :=
  fun i j ↦ (r j).bettiPoincarePowerSeries bP i

/-- An entry of the Betti Poincaré matrix is a Betti Poincaré series. -/
@[simp]
theorem bettiPoincarePowerSeriesMatrix_apply (i : I) (j : J) :
    bettiPoincarePowerSeriesMatrix r bP i j = (r j).bettiPoincarePowerSeries bP i :=
  (rfl)

/-- Shifting each resolved module {lean}`M j` by {lean}`d j` multiplies the {lean}`j`th column of
the Betti Poincaré matrix by $`q^{d j}`. -/
theorem bettiPoincarePowerSeriesMatrix_shiftObj (d : J → ℤ) (i : I) (j : J) :
    bettiPoincarePowerSeriesMatrix (fun j ↦ (r j).shiftObj (d j)) bP i j =
      PowerSeries.C (T (d j)) * bettiPoincarePowerSeriesMatrix r bP i j :=
  (r j).bettiPoincarePowerSeries_shiftObj bP (d j) i

end Definition

/-! ### Minimal-resolution independence and shift laws -/

section MinimalUniqueness

variable {k : Type uk} [CommRing k] {A : Type uA} [Ring A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A} [DirectSum.Decomposition 𝒜]
  {I : Type uI}

namespace GradedProjectiveResolution

variable {M : GradedModuleCat.{uA} 𝒜}
  {r₁ r₂ : GradedProjectiveResolution.{uk, uA, uA, uA} 𝒜 M.grading}

section Independence

variable [∀ n, Module.Finite A (r₁.X n)] [∀ n, Module.Finite A (r₂.X n)]
  (bP : Module.Basis I (LaurentPolynomial ℤ)
    (LaurentK0.{uA} (gradedFiniteProjectiveModulesExactStructure 𝒜)))

/-- *The Betti Poincaré series does not depend on the minimal resolution*: any two minimal graded
projective resolutions of {lean}`M` with finitely generated bounded-below terms define the same
Betti Poincaré series at every basis vector. -/
theorem IsMinimal.bettiPoincarePowerSeries_eq
    (hr₁ : r₁.IsMinimal) (hr₂ : r₂.IsMinimal)
    (hb₁ : ∀ n, ∃ b : ℤ, ∀ p < b, (r₁.grading n).piece p = ⊥)
    (hb₂ : ∀ n, ∃ b : ℤ, ∀ p < b, (r₂.grading n).piece p = ⊥) (i : I) :
    r₁.bettiPoincarePowerSeries bP i = r₂.bettiPoincarePowerSeries bP i := by
  ext n : 1
  simp only [coeff_bettiPoincarePowerSeries, hr₁.of_finiteProjectiveTerm_eq hr₂ hb₁ hb₂ n]

/-- *Minimal-resolution independence over a nonnegatively graded algebra*: any two minimal graded
projective resolutions of {lean}`M` with finitely generated terms define the same Betti Poincaré
series. -/
theorem IsMinimal.bettiPoincarePowerSeries_eq_of_nonneg
    (hneg : ∀ p < 0, 𝒜 p = ⊥) (hr₁ : r₁.IsMinimal) (hr₂ : r₂.IsMinimal) (i : I) :
    r₁.bettiPoincarePowerSeries bP i = r₂.bettiPoincarePowerSeries bP i :=
  hr₁.bettiPoincarePowerSeries_eq bP hr₂
    (fun _ ↦ InternalGrading.exists_piece_eq_bot_of_lt_of_moduleFinite 𝒜 hneg)
    (fun _ ↦ InternalGrading.exists_piece_eq_bot_of_lt_of_moduleFinite 𝒜 hneg) i

end Independence

section Shift

variable [∀ n, Module.Finite A (r₁.X n)] {d : ℤ}
  {r' : GradedProjectiveResolution.{uk, uA, uA, uA} 𝒜 (M.shiftObj d).grading}
  [∀ n, Module.Finite A (r'.X n)]
  (bP : Module.Basis I (LaurentPolynomial ℤ)
    (LaurentK0.{uA} (gradedFiniteProjectiveModulesExactStructure 𝒜)))

/-- *The Betti Poincaré series of $`M\{d\}` is $`q^d` times that of {lean}`M`*, for any minimal
resolutions {lean}`r'` of $`M\{d\}` and {lean}`r₁` of {lean}`M` with finitely generated
bounded-below terms. -/
theorem IsMinimal.bettiPoincarePowerSeries_shiftObj_eq
    (hr' : r'.IsMinimal) (hr₁ : r₁.IsMinimal)
    (hb' : ∀ n, ∃ b : ℤ, ∀ p < b, (r'.grading n).piece p = ⊥)
    (hb₁ : ∀ n, ∃ b : ℤ, ∀ p < b, (r₁.grading n).piece p = ⊥) (i : I) :
    r'.bettiPoincarePowerSeries bP i =
      PowerSeries.C (T d) * r₁.bettiPoincarePowerSeries bP i := by
  have hb₁' : ∀ n, ∃ b : ℤ, ∀ p < b, ((r₁.shiftObj d).grading n).piece p = ⊥ := fun n ↦ by
    obtain ⟨b, hbn⟩ := hb₁ n
    refine ⟨b + d, fun p hp ↦ ?_⟩
    simpa [sub_eq_add_neg] using hbn (p - d) (by omega)
  exact (hr'.bettiPoincarePowerSeries_eq bP ((r₁.isMinimal_shiftObj_iff d).mpr hr₁)
    hb' hb₁' i).trans (r₁.bettiPoincarePowerSeries_shiftObj bP d i)

/-- Over a nonnegatively graded algebra, the Betti Poincaré series of any minimal resolution
{lean}`r'` of $`M\{d\}` with finitely generated terms is $`q^d` times that of any minimal resolution
{lean}`r₁` of {lean}`M` with finitely generated terms. -/
theorem IsMinimal.bettiPoincarePowerSeries_shiftObj_eq_of_nonneg
    (hneg : ∀ p < 0, 𝒜 p = ⊥) (hr' : r'.IsMinimal) (hr₁ : r₁.IsMinimal) (i : I) :
    r'.bettiPoincarePowerSeries bP i =
      PowerSeries.C (T d) * r₁.bettiPoincarePowerSeries bP i :=
  hr'.bettiPoincarePowerSeries_shiftObj_eq bP hr₁
    (fun _ ↦ InternalGrading.exists_piece_eq_bot_of_lt_of_moduleFinite 𝒜 hneg)
    (fun _ ↦ InternalGrading.exists_piece_eq_bot_of_lt_of_moduleFinite 𝒜 hneg) i

end Shift

/-! ### Resolutions with terms finite over the base ring -/

/-- *Minimal-resolution independence for {lean}`k`-finite resolution terms*, without assuming the
algebra grading is nonnegative. -/
theorem IsMinimal.bettiPoincarePowerSeries_eq_of_finite
    [∀ n, Module.Finite k (r₁.X n)] [∀ n, Module.Finite k (r₂.X n)]
    (bP : Module.Basis I (LaurentPolynomial ℤ)
      (LaurentK0.{uA} (gradedFiniteProjectiveModulesExactStructure 𝒜)))
    (hr₁ : r₁.IsMinimal) (hr₂ : r₂.IsMinimal) (i : I) :
    let _ : ∀ n, Module.Finite A (r₁.X n) := fun n ↦ Module.Finite.of_restrictScalars_finite k A _
    let _ : ∀ n, Module.Finite A (r₂.X n) := fun n ↦ Module.Finite.of_restrictScalars_finite k A _
    r₁.bettiPoincarePowerSeries bP i = r₂.bettiPoincarePowerSeries bP i := by
  intro h₁ h₂
  exact hr₁.bettiPoincarePowerSeries_eq bP hr₂
    (fun n ↦ (r₁.grading n).exists_piece_eq_bot_of_lt_of_finite)
    (fun n ↦ (r₂.grading n).exists_piece_eq_bot_of_lt_of_finite) i

/-- For minimal resolutions of $`M\{d\}` and {lean}`M` with {lean}`k`-finite terms, the Betti
Poincaré series of $`M\{d\}` is $`q^d` times that of {lean}`M`, without assuming the algebra grading
is nonnegative. -/
theorem IsMinimal.bettiPoincarePowerSeries_shiftObj_eq_of_finite {d : ℤ}
    {r' : GradedProjectiveResolution.{uk, uA, uA, uA} 𝒜 (M.shiftObj d).grading}
    [∀ n, Module.Finite k (r'.X n)] [∀ n, Module.Finite k (r₁.X n)]
    (bP : Module.Basis I (LaurentPolynomial ℤ)
      (LaurentK0.{uA} (gradedFiniteProjectiveModulesExactStructure 𝒜)))
    (hr' : r'.IsMinimal) (hr₁ : r₁.IsMinimal) (i : I) :
    let _ : ∀ n, Module.Finite A (r'.X n) := fun n ↦ Module.Finite.of_restrictScalars_finite k A _
    let _ : ∀ n, Module.Finite A (r₁.X n) := fun n ↦ Module.Finite.of_restrictScalars_finite k A _
    r'.bettiPoincarePowerSeries bP i =
      PowerSeries.C (T d) * r₁.bettiPoincarePowerSeries bP i := by
  intro h₁ h₂
  exact hr'.bettiPoincarePowerSeries_shiftObj_eq bP hr₁
    (fun n ↦ (r'.grading n).exists_piece_eq_bot_of_lt_of_finite)
    (fun n ↦ (r₁.grading n).exists_piece_eq_bot_of_lt_of_finite) i

end GradedProjectiveResolution

variable {J : Type uJ} {M : J → GradedModuleCat.{uA} 𝒜}
  {r₁ r₂ : ∀ j, GradedProjectiveResolution.{uk, uA, uA, uA} 𝒜 (M j).grading}
  [∀ j n, Module.Finite A ((r₁ j).X n)] [∀ j n, Module.Finite A ((r₂ j).X n)]
  (bP : Module.Basis I (LaurentPolynomial ℤ)
    (LaurentK0.{uA} (gradedFiniteProjectiveModulesExactStructure 𝒜)))

/-- Any two families of minimal graded projective resolutions with finitely generated bounded-below
terms define the same Betti Poincaré matrix. -/
theorem bettiPoincarePowerSeriesMatrix_eq
    (hr₁ : ∀ j, (r₁ j).IsMinimal) (hr₂ : ∀ j, (r₂ j).IsMinimal)
    (hb₁ : ∀ j n, ∃ b : ℤ, ∀ p < b, ((r₁ j).grading n).piece p = ⊥)
    (hb₂ : ∀ j n, ∃ b : ℤ, ∀ p < b, ((r₂ j).grading n).piece p = ⊥) :
    bettiPoincarePowerSeriesMatrix r₁ bP = bettiPoincarePowerSeriesMatrix r₂ bP :=
  Matrix.ext fun i j ↦ (hr₁ j).bettiPoincarePowerSeries_eq bP (hr₂ j) (hb₁ j) (hb₂ j) i

/-- Over a nonnegatively graded algebra, any two families of minimal graded projective resolutions
with finitely generated terms define the same Betti Poincaré matrix. -/
theorem bettiPoincarePowerSeriesMatrix_eq_of_nonneg
    (hneg : ∀ p < 0, 𝒜 p = ⊥) (hr₁ : ∀ j, (r₁ j).IsMinimal) (hr₂ : ∀ j, (r₂ j).IsMinimal) :
    bettiPoincarePowerSeriesMatrix r₁ bP = bettiPoincarePowerSeriesMatrix r₂ bP :=
  Matrix.ext fun i j ↦ (hr₁ j).bettiPoincarePowerSeries_eq_of_nonneg bP hneg (hr₂ j) i

end MinimalUniqueness

/-! ### Nonnegativity and off-diagonal vanishing for linear resolutions -/

section IdempotentBasis

variable {k : Type uk} [Field k] {A : Type uA} [Ring A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜]
  [HasExt.{w} (GradedModuleCat.{uA} 𝒜)]
  {I : Type uI} {e : I → A}
  (he : ∀ i, IsIdempotentElem (e i)) (he₀ : ∀ i, e i ∈ 𝒜 0)
  (bP : Module.Basis I (LaurentPolynomial ℤ)
    (LaurentK0.{uA} (gradedFiniteProjectiveModulesExactStructure 𝒜)))
  (hbP : ∀ i, bP i = LaurentK0.of.{uA} _
    (gradedIdempotentProjective (he i) (he₀ i)))

include hbP

namespace GradedProjectiveResolution

omit [HasExt.{w} (GradedModuleCat.{uA} 𝒜)]

/-- The coefficients of the Betti Poincaré series of a graded projective resolution at $`P_i` with
$`\operatorname{gdim}(e_i \cdot N) \ne 0` and $`\operatorname{gdim}(e_j \cdot N) = 0` for $`j \ne i`
are nonnegative. -/
theorem coeff_coeff_bettiPoincarePowerSeries_nonneg {M : GradedModuleCat.{uA} 𝒜}
    (r : GradedProjectiveResolution.{uk, uA, uA, uA} 𝒜 M.grading)
    [∀ n, Module.Finite A (r.X n)]
    (N : GradedModuleCat.{uA} 𝒜) [Module.Finite k N]
    (hconc : ∀ p, p ≠ 0 → N.grading.piece p = ⊥) (i : I)
    (hne : ∀ j, j ≠ i → N.smulGradedDimension (e j) = 0)
    (hself : N.smulGradedDimension (e i) ≠ 0) (n : ℕ) (j : ℤ) :
    0 ≤ (PowerSeries.coeff n (r.bettiPoincarePowerSeries bP i)).coeff j := by
  rw [coeff_bettiPoincarePowerSeries]
  exact coeff_repr_projective_nonneg he he₀ bP hbP (r.finiteProjectiveTerm n) N hconc i hne hself j

/-- For a linear resolution {lean}`r` with finitely generated terms (without assuming minimality,
{name}`HasExt`, finite-dimensionality of {lean}`A`, or a nonnegative algebra grading), all
off-diagonal coefficients of {lean}`r.bettiPoincarePowerSeries bP i` vanish when there is a
finite-dimensional degree-zero target {lean}`N` with $`\operatorname{gdim}(e_j \cdot N) = 0` for
$`j \ne i` and $`\operatorname{gdim}(e_i \cdot N) \ne 0`. -/
theorem IsLinear.coeff_coeff_bettiPoincarePowerSeries_eq_zero_of_ne
    {M : GradedModuleCat.{uA} 𝒜}
    {r : GradedProjectiveResolution.{uk, uA, uA, uA} 𝒜 M.grading}
    [∀ n, Module.Finite A (r.X n)] (hr : r.IsLinear)
    (N : GradedModuleCat.{uA} 𝒜) [Module.Finite k N]
    (hconc : ∀ p, p ≠ 0 → N.grading.piece p = ⊥) (i : I)
    (hne : ∀ j, j ≠ i → N.smulGradedDimension (e j) = 0)
    (hself : N.smulGradedDimension (e i) ≠ 0)
    (n : ℕ) (p : ℤ) (hnp : (n : ℤ) ≠ p) :
    (PowerSeries.coeff n (r.bettiPoincarePowerSeries bP i)).coeff p = 0 := by
  have hd0 : (Module.finrank k ↥(e i • N.grading.piece 0) : ℤ) ≠ 0 :=
    ne_of_gt <| Int.natCast_pos.mpr
      (N.finrank_smul_piece_zero_pos_of_concentrated (e i) hconc hself)
  have hgen : (r.finiteProjectiveTerm n).obj.grading.IsGeneratedInDegree A (n : ℤ) := by
    rw [finiteProjectiveTerm_obj]
    exact (isLinear_iff.mp hr) n
  have hmul := congrArg (fun f : LaurentPolynomial ℤ ↦ f.coeff p)
    (smulGradedDimension_mul_repr_of_isGeneratedInDegree he he₀ bP hbP
      (r.finiteProjectiveTerm n) hgen N hconc i hne)
  rw [GradedModuleCat.smulGradedDimension_eq_C_of_concentrated _ _ hconc, coeff_C_mul,
    ← coeff_bettiPoincarePowerSeries, ← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply, ite_eq_right hnp.symm] at hmul
  exact (mul_eq_zero.mp hmul).resolve_left hd0

end GradedProjectiveResolution

/-! ### Comparison with bigraded Ext -/

section BettiExtComparison

namespace GradedProjectiveResolution

variable {M : GradedModuleCat.{uA} 𝒜}
  {r : GradedProjectiveResolution.{uk, uA, uA, uA} 𝒜 M.grading}
  [∀ n, Module.Finite A (r.X n)]

/-- *Betti numbers are Ext dimensions.* For a minimal resolution of {lean}`M` and a
finite-dimensional degree-zero target {lean}`N` with $`\operatorname{gdim}(e_j \cdot N) = 0` for
every $`j \ne i`, the coefficient of $`q^j t^n` in $`\operatorname{gdim}(e_i \cdot N)` times the
Betti Poincaré series at $`P_i` is $`\dim_k \operatorname{Ext}^n(M, N\{j\})`. Neither
finite-dimensionality of {lean}`A` nor a nonnegative grading is assumed. -/
theorem IsMinimal.coeff_smulGradedDimension_mul_coeff_bettiPoincarePowerSeries (hr : r.IsMinimal)
    (N : GradedModuleCat.{uA} 𝒜) [Module.Finite k N]
    (hconc : ∀ p, p ≠ 0 → N.grading.piece p = ⊥) (i : I)
    (hne : ∀ j, j ≠ i → N.smulGradedDimension (e j) = 0) (n : ℕ) (j : ℤ) :
    (N.smulGradedDimension (e i) *
        PowerSeries.coeff n (r.bettiPoincarePowerSeries bP i)).coeff j =
      Module.finrank k (Ext.{w} M (N.shiftObj j) n) := by
  have hN := GradedModuleCat.shiftObj_piece_eq_bot_of_concentrated hconc j
  rw [coeff_bettiPoincarePowerSeries,
    ← GradedModuleCat.invert_smulGradedDimension_of_concentrated (e i) N hconc,
    coeff_invert_smulGradedDimension_mul_repr he he₀ bP hbP _ N i hne, finiteProjectiveTerm_obj]
  exact congrArg _ (hr.extLinearEquiv
    ((N.shiftObj j).positive_smul_top_eq_bot_of_concentrated _ hN) n).finrank_eq

/-- With normalized diagonal dimension $`\operatorname{gdim}(e_i \cdot N) = 1` and
$`\operatorname{gdim}(e_j \cdot N) = 0` for $`j \ne i`, the coefficient of $`q^j t^n` in the Betti
Poincaré series of a minimal resolution at $`P_i` is $`\dim_k \operatorname{Ext}^n(M, N\{j\})`. -/
theorem IsMinimal.coeff_coeff_bettiPoincarePowerSeries (hr : r.IsMinimal)
    (N : GradedModuleCat.{uA} 𝒜) [Module.Finite k N]
    (hconc : ∀ p, p ≠ 0 → N.grading.piece p = ⊥) (i : I)
    (hne : ∀ j, j ≠ i → N.smulGradedDimension (e j) = 0)
    (hself : N.smulGradedDimension (e i) = 1) (n : ℕ) (j : ℤ) :
    (PowerSeries.coeff n (r.bettiPoincarePowerSeries bP i)).coeff j =
      Module.finrank k (Ext.{w} M (N.shiftObj j) n) := by
  simpa only [hself, one_mul] using
    hr.coeff_smulGradedDimension_mul_coeff_bettiPoincarePowerSeries he he₀ bP hbP N hconc i hne
      n j

/-- *The Betti series computes the Ext Poincaré series against {lean}`N`.* For a minimal resolution
of {lean}`M` and a finite-dimensional degree-zero target {lean}`N` with
$`\operatorname{gdim}(e_j \cdot N) = 0` for every $`j \ne i`, the constant
$`\operatorname{gdim}(e_i \cdot N)` times the Betti Poincaré series at $`P_i` is the bigraded Ext
Poincaré series of {lean}`M` against {lean}`N`, without assuming {lean}`A` is finite-dimensional
over {lean}`k`. -/
theorem IsMinimal.C_smulGradedDimension_mul_bettiPoincarePowerSeries (hr : r.IsMinimal)
    (N : GradedModuleCat.{uA} 𝒜) [Module.Finite k N]
    (hconc : ∀ p, p ≠ 0 → N.grading.piece p = ⊥) (i : I)
    (hne : ∀ j, j ≠ i → N.smulGradedDimension (e j) = 0)
    (h : IsGradedExtInternallyFinite.{w} k (GradedModuleCat.shift 𝒜) M N :=
      hr.isGradedExtInternallyFinite hconc) :
    PowerSeries.C (N.smulGradedDimension (e i)) * r.bettiPoincarePowerSeries bP i =
      bigradedExtPoincarePowerSeries k (GradedModuleCat.shift 𝒜) h := by
  ext n j
  rw [PowerSeries.coeff_C_mul,
    hr.coeff_smulGradedDimension_mul_coeff_bettiPoincarePowerSeries he he₀ bP hbP N hconc i hne,
    coeff_coeff_bigradedExtPoincarePowerSeries]
  exact congrArg _ (extLinearEquivOfIso k (Iso.refl M)
    ((GradedModuleCat.shiftPowIso 𝒜 j).app N) n).finrank_eq.symm

/-- With normalized diagonal dimension $`\operatorname{gdim}(e_i \cdot N) = 1` and
$`\operatorname{gdim}(e_j \cdot N) = 0` for $`j \ne i`, the Betti Poincaré series of a minimal
resolution at $`P_i` is the bigraded Ext Poincaré series of {lean}`M` against {lean}`N`. -/
theorem IsMinimal.bettiPoincarePowerSeries_eq_bigradedExtPoincarePowerSeries (hr : r.IsMinimal)
    (N : GradedModuleCat.{uA} 𝒜) [Module.Finite k N]
    (hconc : ∀ p, p ≠ 0 → N.grading.piece p = ⊥) (i : I)
    (hne : ∀ j, j ≠ i → N.smulGradedDimension (e j) = 0)
    (hself : N.smulGradedDimension (e i) = 1)
    (h : IsGradedExtInternallyFinite.{w} k (GradedModuleCat.shift 𝒜) M N :=
      hr.isGradedExtInternallyFinite hconc) :
    r.bettiPoincarePowerSeries bP i =
      bigradedExtPoincarePowerSeries k (GradedModuleCat.shift 𝒜) h := by
  simpa only [hself, map_one, one_mul] using
    hr.C_smulGradedDimension_mul_bettiPoincarePowerSeries he he₀ bP hbP N hconc i hne h

/-- A coefficient of the Betti Poincaré series of a minimal resolution at $`P_i` with
$`\operatorname{gdim}(e_i \cdot N) \ne 0` and $`\operatorname{gdim}(e_j \cdot N) = 0` for $`j \ne i`
vanishes exactly when the corresponding Ext group into the shifted target vanishes. -/
theorem IsMinimal.coeff_coeff_bettiPoincarePowerSeries_eq_zero_iff (hr : r.IsMinimal)
    (N : GradedModuleCat.{uA} 𝒜) [Module.Finite k N]
    (hconc : ∀ p, p ≠ 0 → N.grading.piece p = ⊥) (i : I)
    (hne : ∀ j, j ≠ i → N.smulGradedDimension (e j) = 0)
    (hself : N.smulGradedDimension (e i) ≠ 0) (n : ℕ) (j : ℤ) :
    (PowerSeries.coeff n (r.bettiPoincarePowerSeries bP i)).coeff j = 0 ↔
      Subsingleton (Ext.{w} M (N.shiftObj j) n) := by
  let hfin := hr.isGradedExtInternallyFinite hconc
  have : FiniteDimensional k (Ext.{w} M (N.shiftObj j) n) :=
    ((hfin.isExtFinite j).of_iso (Iso.refl M)
      ((GradedModuleCat.shiftPowIso 𝒜 j).app N)).finiteDimensional n
  have hcoeff := hr.coeff_smulGradedDimension_mul_coeff_bettiPoincarePowerSeries he he₀ bP hbP N
    hconc i hne n j
  rw [GradedModuleCat.smulGradedDimension_eq_C_of_concentrated _ _ hconc, coeff_C_mul] at hcoeff
  have hc := Int.natCast_pos.mpr
    (N.finrank_smul_piece_zero_pos_of_concentrated (e i) hconc hself)
  rw [← Module.finrank_zero_iff (R := k), ← Int.natCast_eq_zero, ← hcoeff, mul_eq_zero,
    or_iff_right hc.ne']

private theorem IsMinimal.C_finrank_mul_bettiPoincarePowerSeries (hr : r.IsMinimal)
    (N : GradedModuleCat.{uA} 𝒜) [Module.Finite k N]
    (hconc : ∀ p, p ≠ 0 → N.grading.piece p = ⊥) (i : I)
    (hne : ∀ j, j ≠ i → N.smulGradedDimension (e j) = 0)
    (h : IsGradedExtInternallyFinite.{w} k (GradedModuleCat.shift 𝒜) M N) :
    PowerSeries.C (C (Module.finrank k ↥(e i • N.grading.piece 0) : ℤ)) *
        r.bettiPoincarePowerSeries bP i =
      bigradedExtPoincarePowerSeries k (GradedModuleCat.shift 𝒜) h := by
  simpa only [GradedModuleCat.smulGradedDimension_eq_C_of_concentrated _ _ hconc] using
    hr.C_smulGradedDimension_mul_bettiPoincarePowerSeries he he₀ bP hbP N hconc i hne h

/-- At $`t = -1`, $`\dim_k(e_i \cdot N_0)` times the Alexander-graded Euler power series of
{lean}`r.bettiPoincarePowerSeries bP i` equals the Alexander-graded Euler power series of
{name}`bigradedExtPoincarePowerSeries`, with the Ext Euler witness supplied by default. -/
theorem IsMinimal.C_finrank_mul_eulerPowerSeries (hr : r.IsMinimal)
    (N : GradedModuleCat.{uA} 𝒜) [Module.Finite k N]
    (hconc : ∀ p, p ≠ 0 → N.grading.piece p = ⊥) (i : I)
    (hne : ∀ j, j ≠ i → N.smulGradedDimension (e j) = 0)
    (hB : Bigraded.HasEulerPowerSeries (r.bettiPoincarePowerSeries bP i))
    (h : IsGradedExtInternallyFinite.{w} k (GradedModuleCat.shift 𝒜) M N :=
      hr.isGradedExtInternallyFinite hconc)
    (hE : Bigraded.HasEulerPowerSeries
      (bigradedExtPoincarePowerSeries k (GradedModuleCat.shift 𝒜) h) := (by
        rw [← hr.C_finrank_mul_bettiPoincarePowerSeries he he₀ bP hbP N hconc i hne h]
        exact hB.C_mul _)) :
    PowerSeries.C (Module.finrank k ↥(e i • N.grading.piece 0) : ℤ) *
        Bigraded.eulerPowerSeries hB =
      Bigraded.eulerPowerSeries hE := by
  rw [← Bigraded.eulerPowerSeries_C_mul hB _ (hB.C_mul _)]
  exact Bigraded.eulerPowerSeries_congr _ _
    (hr.C_finrank_mul_bettiPoincarePowerSeries he he₀ bP hbP N hconc i hne h)

end GradedProjectiveResolution

/-- *Matrix Betti–Ext comparison*: when $`\operatorname{gdim}(e_i \cdot S_i) = 1` for all $`i`, the
transpose of the Betti Poincaré matrix of minimal resolutions $`r_j` of finite-dimensional
degree-zero $`S_j` equals {name}`bigradedExtPoincarePowerSeriesMatrix`. -/
theorem bettiPoincarePowerSeriesMatrix_transpose_eq_bigradedExtPoincarePowerSeriesMatrix
    (S : I → GradedModuleCat.{uA} 𝒜) [∀ i, Module.Finite k (S i)]
    (hne : Pairwise fun i j => (S j).smulGradedDimension (e i) = 0)
    (hconc : ∀ i p, p ≠ 0 → (S i).grading.piece p = ⊥)
    (hself : ∀ i, (S i).smulGradedDimension (e i) = 1)
    (r : ∀ j, GradedProjectiveResolution.{uk, uA, uA, uA} 𝒜 (S j).grading)
    [∀ j n, Module.Finite A ((r j).X n)] (hr : ∀ j, (r j).IsMinimal)
    (h : ∀ i j, IsGradedExtInternallyFinite.{w} k (GradedModuleCat.shift 𝒜) (S i) (S j) :=
      fun i j ↦ (hr i).isGradedExtInternallyFinite (hconc j)) :
    (bettiPoincarePowerSeriesMatrix r bP)ᵀ =
      bigradedExtPoincarePowerSeriesMatrix S h :=
  Matrix.ext fun j i ↦ by
    rw [Matrix.transpose_apply, bettiPoincarePowerSeriesMatrix_apply,
      bigradedExtPoincarePowerSeriesMatrix_apply]
    exact (hr j).bettiPoincarePowerSeries_eq_bigradedExtPoincarePowerSeries
      he he₀ bP hbP (S i) (hconc i) i (fun _ hli => hne hli) (hself i) (h j i)

end BettiExtComparison

omit [HasExt.{w} (GradedModuleCat.{uA} 𝒜)]

/-! ### Lower-triangularity and Euler power series -/

namespace GradedProjectiveResolution

variable {M : GradedModuleCat.{uA} 𝒜}
  {r : GradedProjectiveResolution.{uk, uA, uA, uA} 𝒜 M.grading}

section FiniteTerms

variable [∀ n, Module.Finite A (r.X n)]

/-- *The Betti Poincaré series of a bounded-below minimal resolution vanishes below a shifted
diagonal.* If {lean}`M` vanishes in internal degrees below {lean}`c` and the terms of {lean}`r` have
gradings bounded below, then at every $`P_i` detected by a degree-zero target {lean}`N` with
$`\operatorname{gdim}(e_j \cdot N) = 0` for $`j \ne i` and
$`\operatorname{gdim}(e_i \cdot N) \ne 0`, the coefficient of $`q^j t^n` vanishes whenever
$`j < c + n`. -/
theorem IsMinimal.coeff_coeff_bettiPoincarePowerSeries_eq_zero_of_lt_of_bddBelow (hr : r.IsMinimal)
    {c : ℤ} (hM : ∀ p < c, M.grading.piece p = ⊥)
    (hb : ∀ m, ∃ b : ℤ, ∀ p < b, (r.grading m).piece p = ⊥)
    (N : GradedModuleCat.{uA} 𝒜) [Module.Finite k N]
    (hconc : ∀ p, p ≠ 0 → N.grading.piece p = ⊥) (i : I)
    (hne : ∀ j, j ≠ i → N.smulGradedDimension (e j) = 0)
    (hself : N.smulGradedDimension (e i) ≠ 0) {n : ℕ} {j : ℤ} (hjn : j < c + n) :
    (PowerSeries.coeff n (r.bettiPoincarePowerSeries bP i)).coeff j = 0 := by
  let := HasExt.standard (GradedModuleCat.{uA} 𝒜)
  rw [hr.coeff_coeff_bettiPoincarePowerSeries_eq_zero_iff he he₀ bP hbP N hconc i hne hself]
  exact GradedModuleCat.subsingleton_gradedExt_iff_subsingleton_ext_shiftObj.mp
    (hr.subsingleton_gradedExt_of_lt_of_bddBelow hM hb hconc hjn)

/-- Over a nonnegatively graded algebra, if {lean}`M` vanishes in internal degrees below {lean}`c`,
then at every $`P_i` detected by a degree-zero target {lean}`N` with
$`\operatorname{gdim}(e_j \cdot N) = 0` for $`j \ne i` and
$`\operatorname{gdim}(e_i \cdot N) \ne 0`, the coefficient of $`q^j t^n` in the Betti Poincaré
series of {lean}`r` vanishes whenever $`j < c + n`, without assuming {lean}`A` is finite-dimensional
over {lean}`k`. -/
theorem IsMinimal.coeff_coeff_bettiPoincarePowerSeries_eq_zero_of_lt_of_nonneg (hr : r.IsMinimal)
    (hneg : ∀ p < 0, 𝒜 p = ⊥) {c : ℤ} (hM : ∀ p < c, M.grading.piece p = ⊥)
    (N : GradedModuleCat.{uA} 𝒜) [Module.Finite k N]
    (hconc : ∀ p, p ≠ 0 → N.grading.piece p = ⊥) (i : I)
    (hne : ∀ j, j ≠ i → N.smulGradedDimension (e j) = 0)
    (hself : N.smulGradedDimension (e i) ≠ 0) {n : ℕ} {j : ℤ} (hjn : j < c + n) :
    (PowerSeries.coeff n (r.bettiPoincarePowerSeries bP i)).coeff j = 0 :=
  hr.coeff_coeff_bettiPoincarePowerSeries_eq_zero_of_lt_of_bddBelow he he₀ bP hbP hM
    (fun _ ↦ InternalGrading.exists_piece_eq_bot_of_lt_of_moduleFinite 𝒜 hneg) N hconc i hne
    hself hjn

/-- For a bounded-below minimal resolution of a module vanishing in negative internal degrees, the
Betti Poincaré series at every $`P_i` detected by a degree-zero target {lean}`N` with
$`\operatorname{gdim}(e_j \cdot N) = 0` for $`j \ne i` and $`\operatorname{gdim}(e_i \cdot N) \ne 0`
satisfies {name}`Bigraded.HasEulerPowerSeries`. -/
theorem IsMinimal.hasEulerPowerSeries_bettiPoincarePowerSeries_of_bddBelow (hr : r.IsMinimal)
    (hM : ∀ p < 0, M.grading.piece p = ⊥)
    (hb : ∀ m, ∃ b : ℤ, ∀ p < b, (r.grading m).piece p = ⊥)
    (N : GradedModuleCat.{uA} 𝒜) [Module.Finite k N]
    (hconc : ∀ p, p ≠ 0 → N.grading.piece p = ⊥) (i : I)
    (hne : ∀ j, j ≠ i → N.smulGradedDimension (e j) = 0)
    (hself : N.smulGradedDimension (e i) ≠ 0) :
    Bigraded.HasEulerPowerSeries (r.bettiPoincarePowerSeries bP i) :=
  Bigraded.HasEulerPowerSeries.of_lowerTriangular fun _ _ han ↦
    hr.coeff_coeff_bettiPoincarePowerSeries_eq_zero_of_lt_of_bddBelow he he₀ bP hbP hM hb N hconc
      i hne hself (by omega)

/-- Over a nonnegatively graded algebra, the Betti Poincaré series of a minimal resolution of a
module vanishing in negative internal degrees satisfies {name}`Bigraded.HasEulerPowerSeries` at
every $`P_i` detected by a degree-zero target {lean}`N` with $`\operatorname{gdim}(e_j \cdot N) = 0`
for $`j \ne i` and $`\operatorname{gdim}(e_i \cdot N) \ne 0`, without assuming {lean}`A` is
finite-dimensional over {lean}`k`. -/
theorem IsMinimal.hasEulerPowerSeries_bettiPoincarePowerSeries_of_nonneg (hr : r.IsMinimal)
    (hneg : ∀ p < 0, 𝒜 p = ⊥) (hM : ∀ p < 0, M.grading.piece p = ⊥)
    (N : GradedModuleCat.{uA} 𝒜) [Module.Finite k N]
    (hconc : ∀ p, p ≠ 0 → N.grading.piece p = ⊥) (i : I)
    (hne : ∀ j, j ≠ i → N.smulGradedDimension (e j) = 0)
    (hself : N.smulGradedDimension (e i) ≠ 0) :
    Bigraded.HasEulerPowerSeries (r.bettiPoincarePowerSeries bP i) :=
  hr.hasEulerPowerSeries_bettiPoincarePowerSeries_of_bddBelow he he₀ bP hbP hM
    (fun _ ↦ InternalGrading.exists_piece_eq_bot_of_lt_of_moduleFinite 𝒜 hneg) N hconc i hne hself

end FiniteTerms

/-- *The Betti Poincaré series of a minimal resolution with {lean}`k`-finite terms vanishes below a
shifted diagonal*, without assuming the algebra grading is nonnegative. -/
theorem IsMinimal.coeff_coeff_bettiPoincarePowerSeries_eq_zero_of_lt
    [∀ n, Module.Finite k (r.X n)] (hr : r.IsMinimal) {c : ℤ}
    (hM : ∀ p < c, M.grading.piece p = ⊥)
    (N : GradedModuleCat.{uA} 𝒜) [Module.Finite k N]
    (hconc : ∀ p, p ≠ 0 → N.grading.piece p = ⊥) (i : I)
    (hne : ∀ j, j ≠ i → N.smulGradedDimension (e j) = 0)
    (hself : N.smulGradedDimension (e i) ≠ 0) {n : ℕ} {j : ℤ} (hjn : j < c + n) :
    let _ : ∀ n, Module.Finite A (r.X n) := fun n ↦ Module.Finite.of_restrictScalars_finite k A _
    (PowerSeries.coeff n (r.bettiPoincarePowerSeries bP i)).coeff j = 0 := by
  intro hfin
  exact hr.coeff_coeff_bettiPoincarePowerSeries_eq_zero_of_lt_of_bddBelow he he₀ bP hbP hM
    (fun n ↦ (r.grading n).exists_piece_eq_bot_of_lt_of_finite) N hconc i hne hself hjn

/-- The Betti Poincaré series of a minimal resolution with {lean}`k`-finite terms of a module
vanishing in negative internal degrees, at every $`P_i` detected by a degree-zero target {lean}`N`
with $`\operatorname{gdim}(e_j \cdot N) = 0` for $`j \ne i` and
$`\operatorname{gdim}(e_i \cdot N) \ne 0`, has an Alexander-graded Euler power series: its value at
$`t = -1` is defined coefficientwise in $`q`. -/
theorem IsMinimal.hasEulerPowerSeries_bettiPoincarePowerSeries
    [∀ n, Module.Finite k (r.X n)] (hr : r.IsMinimal)
    (hM : ∀ p < 0, M.grading.piece p = ⊥)
    (N : GradedModuleCat.{uA} 𝒜) [Module.Finite k N]
    (hconc : ∀ p, p ≠ 0 → N.grading.piece p = ⊥) (i : I)
    (hne : ∀ j, j ≠ i → N.smulGradedDimension (e j) = 0)
    (hself : N.smulGradedDimension (e i) ≠ 0) :
    let _ : ∀ n, Module.Finite A (r.X n) := fun n ↦ Module.Finite.of_restrictScalars_finite k A _
    Bigraded.HasEulerPowerSeries (r.bettiPoincarePowerSeries bP i) := by
  intro hfin
  exact hr.hasEulerPowerSeries_bettiPoincarePowerSeries_of_bddBelow he he₀ bP hbP hM
    (fun n ↦ (r.grading n).exists_piece_eq_bot_of_lt_of_finite) N hconc i hne hself

end GradedProjectiveResolution

end IdempotentBasis

/-! ### Diagonal-support characterizations of linear resolutions -/

section Linearity

variable {k : Type uk} [Field k] {A : Type uA} [Ring A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜] [Module.Finite k (𝒜 0)]
  {I : Type uI}
  {e : I → A} (he : ∀ i, IsIdempotentElem (e i)) (he₀ : ∀ i, e i ∈ 𝒜 0)
  (bP : Module.Basis I (LaurentPolynomial ℤ)
    (LaurentK0.{uA} (gradedFiniteProjectiveModulesExactStructure 𝒜)))
  (hbP : ∀ i, bP i = LaurentK0.of.{uA} _
    (gradedIdempotentProjective (he i) (he₀ i)))

include hbP

namespace GradedProjectiveResolution

variable {M : GradedModuleCat.{uA} 𝒜}
  (r : GradedProjectiveResolution.{uk, uA, uA, uA} 𝒜 M.grading)
  [∀ n, Module.Finite A (r.X n)]

/-- Over a nonnegatively graded algebra with finite-dimensional degree-zero part, a graded
projective resolution with finitely generated terms is linear if its Betti Poincaré series
in the basis $`[A e_i]` of degree-zero idempotent projectives vanish off the diagonal $`j = n`.
This implication requires neither minimality nor a family of detecting targets. -/
theorem isLinear_of_diagonal_bettiPoincarePowerSeries
    (hneg : ∀ p < 0, 𝒜 p = ⊥)
    (hdiag : ∀ i (n : ℕ) (j : ℤ), (n : ℤ) ≠ j →
      (PowerSeries.coeff n (r.bettiPoincarePowerSeries bP i)).coeff j = 0) : r.IsLinear := by
  apply (isLinear_iff_piece_le_positive_smul_top_of_moduleFinite hneg).mpr
  intro n p hpn
  let P := r.finiteProjectiveTerm n
  apply (r.termObj n).piece_le_positive_smul_top_of_subsingleton_hom hneg p
  rw [← finiteProjectiveTerm_obj]
  let Q := P.obj.degreeQuotient p
  have : Module.Finite A Q := Module.Finite.of_surjective (P.obj.degreeQuotientπ p).hom
    (P.obj.degreeQuotientπ_surjective p)
  let N := Q.shiftObj (-p)
  have hN : ∀ q, q ≠ 0 → N.grading.piece q = ⊥ := by
    simpa only [add_neg_cancel] using GradedModuleCat.shiftObj_piece_eq_bot_of_concentrated
      (N := Q) (p := p) (fun _ hq ↦ P.obj.degreeQuotient_piece_eq_bot hq) (-p)
  have : Module.Finite k N := GradedModuleCat.finite_of_concentrated hN
  let E := GradedModuleCat.shiftFunctorEquivalence 𝒜 p
  -- The counit identifies its source, the shift by p of N = Q{-p}, with Q.
  suffices Subsingleton (P.obj ⟶ (E.inverse ⋙ E.functor).obj Q) from
    (Iso.homCongr (Iso.refl P.obj) (E.counitIso.app Q)).symm.subsingleton
  simp only [E, Functor.comp_obj, GradedModuleCat.shiftFunctorEquivalence_inverse,
    GradedModuleCat.shiftFunctorEquivalence_functor, GradedModuleCat.shiftFunctor_obj]
  exact subsingleton_hom_shiftObj_of_coeff_repr_eq_zero he he₀ bP hbP P N hN p fun i ↦ by
    simpa only [coeff_bettiPoincarePowerSeries] using hdiag i n p hpn.symm

end GradedProjectiveResolution

variable (S : I → (gradedFiniteModules 𝒜).FullSubcategory)
  (hconc : ∀ i p, p ≠ 0 → (S i).obj.grading.piece p = ⊥)
  (hne : Pairwise fun i j =>
    letI := GradedModuleCat.finite_of_concentrated (hconc j)
    (S j).obj.smulGradedDimension (e i) = 0)
  (hself : ∀ i,
    letI := GradedModuleCat.finite_of_concentrated (hconc i)
    (S i).obj.smulGradedDimension (e i) ≠ 0)

include hne hself

/-- Let {lean}`A` be nonnegatively graded with finite-dimensional {lean}`𝒜 0`. Fix a projective
basis $`[A e_i]` from degree-zero idempotents and finite-dimensional degree-zero targets $`S_i` with
$`\operatorname{gdim}(e_i \cdot S_i) \ne 0` and $`\operatorname{gdim}(e_j \cdot S_i) = 0` for
$`j \ne i`. A graded projective resolution with finitely generated terms is linear exactly when all
its Betti Poincaré series in this basis vanish off the diagonal $`j = n`. The targets need not be
simple or exhaustive. -/
theorem GradedProjectiveResolution.isLinear_iff_diagonal_bettiPoincarePowerSeries
    {M : GradedModuleCat.{uA} 𝒜}
    (r : GradedProjectiveResolution.{uk, uA, uA, uA} 𝒜 M.grading)
    [∀ n, Module.Finite A (r.X n)] (hneg : ∀ p < 0, 𝒜 p = ⊥) :
    r.IsLinear ↔ ∀ i (n : ℕ) (j : ℤ), (n : ℤ) ≠ j →
      (PowerSeries.coeff n (r.bettiPoincarePowerSeries bP i)).coeff j = 0 := by
  refine ⟨fun hr i ↦ ?_, r.isLinear_of_diagonal_bettiPoincarePowerSeries he he₀ bP hbP hneg⟩
  have := GradedModuleCat.finite_of_concentrated (hconc i)
  exact hr.coeff_coeff_bettiPoincarePowerSeries_eq_zero_of_ne he he₀ bP hbP (S i).obj
    (hconc i) i (fun _ hji ↦ hne hji) (hself i)

variable {J : Type uJ} {M : J → GradedModuleCat.{uA} 𝒜}
  (r : ∀ j, GradedProjectiveResolution.{uk, uA, uA, uA} 𝒜 (M j).grading)
  [∀ j n, Module.Finite A ((r j).X n)]

/-- Let {lean}`A` be nonnegatively graded with finite-dimensional {lean}`𝒜 0`. Fix a projective
basis $`[A e_i]` from degree-zero idempotents and finite-dimensional degree-zero targets $`S_i` with
$`\operatorname{gdim}(e_i \cdot S_i) \ne 0` and $`\operatorname{gdim}(e_j \cdot S_i) = 0` for
$`j \ne i`. For a family of graded projective resolutions with finitely generated terms, all
resolutions are linear exactly when every entry of the Betti Poincaré matrix in this basis vanishes
off the diagonal $`p = n`. -/
theorem forall_isLinear_iff_diagonal_bettiPoincarePowerSeriesMatrix
    (hneg : ∀ p < 0, 𝒜 p = ⊥) :
    (∀ j, (r j).IsLinear) ↔ ∀ i j (n : ℕ) (p : ℤ), (n : ℤ) ≠ p →
      (PowerSeries.coeff n (bettiPoincarePowerSeriesMatrix r bP i j)).coeff p = 0 := by
  simp only [bettiPoincarePowerSeriesMatrix_apply]
  rw [forall_comm]
  exact forall_congr' fun j ↦
    (r j).isLinear_iff_diagonal_bettiPoincarePowerSeries he he₀ bP hbP S hconc hne hself hneg

/-- Let {lean}`A` be nonnegatively graded with finite-dimensional {lean}`𝒜 0`. Fix a projective
basis $`[A e_i]` from degree-zero idempotents and finite-dimensional degree-zero targets $`S_i` with
$`\operatorname{gdim}(e_i \cdot S_i) \ne 0` and $`\operatorname{gdim}(e_j \cdot S_i) = 0` for
$`j \ne i`. Given a family of modules with chosen minimal resolutions by finitely generated terms,
all modules admit linear resolutions exactly when every entry of the chosen Betti matrix vanishes
off the diagonal $`p = n`. The resolved modules may be indexed independently of the targets. -/
theorem forall_exists_isLinear_iff_diagonal_bettiPoincarePowerSeriesMatrix
    (hr : ∀ j, (r j).IsMinimal) (hneg : ∀ p < 0, 𝒜 p = ⊥) :
    (∀ j, ∃ r' : GradedProjectiveResolution.{uk, uA, uA, uA} 𝒜 (M j).grading, r'.IsLinear) ↔
      ∀ i j (n : ℕ) (p : ℤ), (n : ℤ) ≠ p →
        (PowerSeries.coeff n (bettiPoincarePowerSeriesMatrix r bP i j)).coeff p = 0 := by
  rw [← forall_isLinear_iff_diagonal_bettiPoincarePowerSeriesMatrix
    he he₀ bP hbP S hconc hne hself r hneg]
  refine ⟨fun hlin j ↦ ?_, fun hlin j ↦ ⟨r j, hlin j⟩⟩
  let := HasExt.standard (GradedModuleCat.{uA} 𝒜)
  apply ((hr j).isLinear_iff_subsingleton_ext_shiftObj_simple_of_moduleFinite hneg).mpr
  intro N _ _ hNzero n p hnp
  obtain ⟨r', hr'⟩ := hlin j
  exact hr'.subsingleton_ext_shiftObj_of_ne hNzero n p hnp

end Linearity

end TauCeti
