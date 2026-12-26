/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Analysis.Complex.Circle
public import TauCeti.Analysis.Matrix.Exponential.UnitaryGroupOf
public import TauCeti.Analysis.Matrix.UnitaryGroup.Torus
public import TauCeti.Analysis.HeisenbergModel.Fock.Basic
public import TauCeti.Topology.Algebra.Group.FirstCountable
public import TauCeti.Topology.Algebra.Group.Units
public import TauCeti.Topology.Instances.Matrix
public import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Basic
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.PrincipalMinorProd
public import TauCeti.RepresentationTheory.Compact.Haar
import TauCeti.Analysis.Matrix.UnitaryGroup.Connected
import TauCeti.Analysis.Matrix.UnitaryGroup.PrincipalMinor
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary
import scripts.DocRoles

set_option doc.verso true

/-!
# The maximal compact subgroup $`K_{\varepsilon}` of $`U(\varepsilon)`, its Haar measure and its
$`K`-type character

Let $`\varepsilon : \iota \to \mathbb{Z}^x` be a sign vector and $`U(\varepsilon)`, that is
{forward_lean (ns := TauCeti.Fock)}`TauCeti.Fock.unitaryGroup ε`, the unitary group of the hermitian
form of $`\operatorname{diag}(\varepsilon)`. This file builds the maximal compact subgroup
$`K = K_{\varepsilon} = U(\varepsilon) \cap U(n)`, its diagonal torus, its Haar probability measure,
and the two functions on $`K` built from the product of principal minors $`m_w`, given by
{name}`Matrix.principalMinorProd` with weight $`w` that the character theory of $`K` is stated with:

* {forward}`TauCeti.Fock.maxCompact` ε: the maximal compact subgroup $`K_{\varepsilon}` of
  $`U(\varepsilon)`, a compact group ({forward}`TauCeti.Fock.isCompact_maxCompact`); every element
  of $`K_{\varepsilon}` is {name}`TauCeti.expU` $`X` for some $`X \in \mathfrak{u}(\varepsilon)`
  ({forward}`TauCeti.Fock.exists_expU_eq_maxCompact`).
* {forward}`TauCeti.Fock.mem_maxCompact_iff_mem_blockDiagonalSubalgebra`: an element of
  $`U(\varepsilon)` lies in $`K_{\varepsilon}` if and only if it is block diagonal, that is,
  commutes with $`\operatorname{diag}(\varepsilon)`.
* {forward}`TauCeti.Fock.mem_maxCompact_iff_mem_unitaryGroup_and_mem_blockDiagonalSubalgebra`:
  $`K_{\varepsilon}` consists of the block diagonal unitary matrices.
* {forward}`TauCeti.Fock.indefiniteUnitaryGroupEquiv_mem_maxCompact_iff`: an element of $`U(p, q)`
  goes into $`K_{\varepsilon}` under the sorting isomorphism
  {name}`TauCeti.Fock.indefiniteUnitaryGroupEquiv` exactly when it is a unitary matrix.
* {forward}`TauCeti.Fock.diagTorusK` ε: the diagonal torus of $`K_{\varepsilon}`,
  $`\operatorname{diag}(t)` for $`t : \iota \to \operatorname{Circle}`, as a homomorphism from
  $`\iota \to \operatorname{Circle}` to $`K_{\varepsilon}`.
* {name}`TauCeti.haarProb` of {forward_lean (ns := TauCeti.Fock)}`TauCeti.Fock.maxCompact ε`: the
  Haar probability measure on $`K_{\varepsilon}`.
* {forward}`TauCeti.Fock.kTypeNormSq` ε w: the squared $`L^2` norm
  $`\|m_w\|^2_K = \int_K |m_w(k)|^2 \, dk`.
* {forward}`TauCeti.Fock.kTypeNormSq_pos`, {forward}`TauCeti.Fock.kTypeNormSq_le_one`: the bounds
  $`0 < \operatorname{kTypeNormSq}(\varepsilon, w) \le 1`.
* {forward}`TauCeti.Fock.kTypeChar` ε w: the continuous class function on $`K_{\varepsilon}`
  $`\chi_w(g) = \left(\int_K m_w(y^{-1} g y) \, dy\right) / \|m_w\|^2_K`, the conjugation average of
  $`m_w` normalised by its squared norm ({forward}`TauCeti.Fock.kTypeChar_conj`).

## Provenance

Adapted from the source's maximal compact subgroup, the source's Haar measure on it and the source's
squared norm of a $`K`-type ([src/Lib/DiscreteSeries/FlenstedJensen/Defs.lean][Defs]) and the
source's $`K`-type character
([src/Lib/DiscreteSeries/Character/WeylCharacterFormula.lean][WeylCharacterFormula]) of grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), with two
formulation changes. First, the source realises $`K_{\varepsilon}` as a subgroup of
$`U(\varepsilon)` itself (as $`U(1)` taken as a subgroup of
$`U(\operatorname{signMatrix}(\varepsilon))` via {name}`Subgroup.subgroupOf`); here it is realised
as a subgroup of $`\operatorname{GL} \iota \mathbb{C}`, the infimum of $`U(\varepsilon)` and the
unitary subgroup; {name}`Subgroup.subgroupOfEquivOfLe` applied to
{forward}`TauCeti.Fock.maxCompact_le_unitaryGroup` identifies the two realisations. Second, the
source's Haar measure is Mathlib's {name}`MeasureTheory.Measure.haarMeasure` applied to ⊤; here it
is the normalised Haar measure {name}`TauCeti.haarProb` of the compact group $`K_{\varepsilon}`, the
unique Haar probability measure on it.

{forward}`TauCeti.Fock.mem_maxCompact_iff_mem_blockDiagonalSubalgebra` is adapted from the source's
membership criterion for its maximal compact subgroup and
[New.conjTranspose\_mul\_self\_eq\_one\_iff\_commute][MaximalCompactMinors-91]
([src/Lib/DiscreteSeries/Holomorphic/MaximalCompactMinors.lean][MaximalCompactMinors]) of the same
repository.

The bounds {forward}`TauCeti.Fock.kTypeNormSq_pos` and {forward}`TauCeti.Fock.kTypeNormSq_le_one`
are adapted from the source's positivity lemma for the squared norm
([src/Lib/DiscreteSeries/FlenstedJensen/Defs.lean][Defs]) and the source's bound on the squared norm
of the weight minors ([src/New/Appendix/DiscreteSeries/GaussianShape.lean][GaussianShape]) of the
same repository.

{forward}`TauCeti.Fock.exists_expU_eq_maxCompact` is adapted from the source's exponential
surjectivity lemma for its maximal compact subgroup
([src/Lib/DiscreteSeries/Holomorphic/HighestVectorExtension.lean][HighestVectorExtension], commit
[72fead1][grhlean-72fead1]) of the same repository, generalized so that $`X` lies in every
centralizer {name}`TauCeti.Fock.blockDiagonalSubalgebra` ε' containing $`k`.

[Defs]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/DiscreteSeries/FlenstedJensen/Defs.lean
[WeylCharacterFormula]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/DiscreteSeries/Character/WeylCharacterFormula.lean
[MaximalCompactMinors]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/DiscreteSeries/Holomorphic/MaximalCompactMinors.lean
[MaximalCompactMinors-91]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/DiscreteSeries/Holomorphic/MaximalCompactMinors.lean#L91
[GaussianShape]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Appendix/DiscreteSeries/GaussianShape.lean
[HighestVectorExtension]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/DiscreteSeries/Holomorphic/HighestVectorExtension.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open MeasureTheory Matrix
open scoped ComplexConjugate Matrix.Norms.L2Operator

namespace TauCeti.Fock

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (ε : ι → ℤˣ)

/-! ### The maximal compact subgroup -/

/-- The *maximal compact subgroup* $`K = K_{\varepsilon} = U(\varepsilon) \cap U(n)` of the unitary
group $`U(\varepsilon)` of the hermitian form of $`\operatorname{diag}(\varepsilon)`: the elements
of $`U(\varepsilon)` that are unitary matrices. As a group it is $`U(p) \times U(q)`, the product of
the unitary groups of the two sign blocks. -/
def maxCompact : Subgroup (GL ι ℂ) :=
  unitaryGroup ε ⊓ unitarySubgroup (GL ι ℂ)

@[simp]
theorem mem_maxCompact_iff {g : GL ι ℂ} :
    g ∈ maxCompact ε ↔ g ∈ unitaryGroup ε ∧ g ∈ unitarySubgroup (GL ι ℂ) :=
  Iff.rfl

theorem maxCompact_le_unitaryGroup : maxCompact ε ≤ unitaryGroup ε :=
  inf_le_left

variable {ε} in
/-- An element of $`U(p, q)` goes into $`K_{\varepsilon}` under
{name}`TauCeti.Fock.indefiniteUnitaryGroupEquiv` exactly when it is a unitary matrix. -/
theorem indefiniteUnitaryGroupEquiv_mem_maxCompact_iff
    {g : TauCeti.Matrix.indefiniteUnitaryGroup {i // ε i = 1} {i // ¬ε i = 1} ℂ} :
    (indefiniteUnitaryGroupEquiv ε g : GL ι ℂ) ∈ maxCompact ε ↔
      g.val.val ∈ Matrix.unitaryGroup _ ℂ := by
  rw [mem_maxCompact_iff, and_iff_right (indefiniteUnitaryGroupEquiv ε g).prop,
    coe_indefiniteUnitaryGroupEquiv,
    ← Equiv.map_reindexGL_unitarySubgroup (Equiv.sumCompl fun i ↦ ε i = 1)]
  exact (Subgroup.mem_map_iff_mem (EquivLike.injective _)).trans
    mem_unitarySubgroup_GL_iff_mem_unitaryGroup

/-- *$`K_{\varepsilon}` is the block-diagonal part of $`U(\varepsilon)`.* An element {lean}`g` of
$`U(\varepsilon)` lies in $`K_{\varepsilon}` if and only if it is block diagonal, that is, its
matrix commutes with {forward_lean}`diag ε` ({name}`TauCeti.Fock.mem_blockDiagonalSubalgebra`). -/
theorem mem_maxCompact_iff_mem_blockDiagonalSubalgebra {g : GL ι ℂ} (hg : g ∈ unitaryGroup ε) :
    g ∈ maxCompact ε ↔ (g : Matrix ι ι ℂ) ∈ blockDiagonalSubalgebra ε := by
  rw [mem_maxCompact_iff, and_iff_right hg, mem_unitarySubgroup_GL_iff_mem_unitaryGroup,
    mem_blockDiagonalSubalgebra]
  exact Matrix.mem_unitary_iff_commute_of_mem_unitaryGroupOf isUnit_signMatrix hg

variable {ε} in
/-- $`K_{\varepsilon}` consists of the unitary matrices that are block diagonal for {lean}`ε`. -/
theorem mem_maxCompact_iff_mem_unitaryGroup_and_mem_blockDiagonalSubalgebra {g : GL ι ℂ} :
    g ∈ maxCompact ε ↔ (g : Matrix ι ι ℂ) ∈ Matrix.unitaryGroup ι ℂ ∧
      (g : Matrix ι ι ℂ) ∈ blockDiagonalSubalgebra ε := by
  rw [mem_maxCompact_iff, ← mem_unitarySubgroup_GL_iff_mem_unitaryGroup]
  refine ⟨fun hg ↦ ⟨hg.2, (mem_maxCompact_iff_mem_blockDiagonalSubalgebra ε hg.1).1
    ((mem_maxCompact_iff ε).2 hg)⟩, fun ⟨hu, hb⟩ ↦ ⟨mem_unitaryGroupOf_iff.2 ?_, hu⟩⟩
  exact (commute_unitary_iff_star_left_conjugate
    (mem_unitarySubgroup_GL_iff_mem_unitaryGroup.1 hu)).1 (mem_blockDiagonalSubalgebra.1 hb)

/-- *$`K_{\varepsilon}` is compact*: it is a closed subset of the compact unitary group. -/
theorem isCompact_maxCompact : IsCompact (maxCompact ε : Set (GL ι ℂ)) := by
  rw [maxCompact, Subgroup.coe_inf]
  exact GeneralLinearGroup.isCompact_unitarySubgroup.inter_left
    (Matrix.isClosed_unitaryGroupOf (signMatrix ε))

instance : CompactSpace (maxCompact ε) :=
  isCompact_iff_compactSpace.1 (isCompact_maxCompact ε)

noncomputable instance : MeasurableSpace (maxCompact ε) := borel _

instance : BorelSpace (maxCompact ε) := ⟨rfl⟩

/-- Every {lean}`k` in {lean}`TauCeti.Fock.maxCompact ε` is {name}`TauCeti.expU` $`X` for some $`X`
in {lean}`Matrix.unitaryLieAlgebraOf (TauCeti.Fock.signMatrix ε)` that lies in every block-diagonal
centralizer {name}`TauCeti.Fock.blockDiagonalSubalgebra` ε' containing {lean}`k`. -/
theorem exists_expU_eq_maxCompact {ε : ι → ℤˣ} (k : maxCompact ε) :
    ∃ X : Matrix.unitaryLieAlgebraOf (signMatrix ε),
      TauCeti.expU X = ⟨k.val, ((mem_maxCompact_iff ε).1 k.property).1⟩ ∧
        ∀ ε' : ι → ℤˣ, (k.val : Matrix ι ι ℂ) ∈ blockDiagonalSubalgebra ε' →
          (X : Matrix ι ι ℂ) ∈ blockDiagonalSubalgebra ε' := by
  have hk := (mem_maxCompact_iff ε).1 k.property
  have h_unitary : (k.val : Matrix ι ι ℂ) ∈ Matrix.unitaryGroup ι ℂ :=
    TauCeti.mem_unitarySubgroup_GL_iff_mem_unitaryGroup.1 hk.2
  obtain ⟨L, h_skew, h_exp_log, h_comm_all⟩ :=
    Matrix.exists_skewHermitian_exp_eq_of_mem_unitaryGroup h_unitary
  have h_comm_ε : Commute (k.val : Matrix ι ι ℂ) (signMatrix ε) :=
    (Matrix.mem_unitary_iff_commute_of_mem_unitaryGroupOf isUnit_signMatrix hk.1).1 h_unitary
  have h_lie : L ∈ Matrix.unitaryLieAlgebraOf (signMatrix ε) := by
    rw [Matrix.mem_unitaryLieAlgebraOf_iff, h_skew, Matrix.neg_mul, (h_comm_all _ h_comm_ε).eq]
  exact ⟨⟨L, h_lie⟩, Subtype.ext (Units.ext (by simpa [TauCeti.coe_expU] using h_exp_log)),
    fun ε' hε' ↦ mem_blockDiagonalSubalgebra.2
      (h_comm_all _ (mem_blockDiagonalSubalgebra.1 hε'))⟩

/-! ### The diagonal torus of $`K_{\varepsilon}` -/

/-- The diagonal torus of the maximal compact subgroup $`K_{\varepsilon}`: the homomorphism sending
$`t : \iota \to \operatorname{Circle}` to the diagonal matrix $`\operatorname{diag}(t)`. A diagonal
matrix with entries of modulus one is unitary ({name}`TauCeti.unitaryTorusHom`), and it preserves
the form of $`\operatorname{diag}(\varepsilon)` because diagonal matrices commute. -/
noncomputable def diagTorusK : (ι → Circle) →* maxCompact ε :=
  (Unitary.toUnits.comp (unitaryTorusHom ι)).codRestrict (maxCompact ε) fun t ↦
    (mem_maxCompact_iff ε).2
      ⟨Matrix.mem_unitaryGroupOf_iff.2 (by
          rw [MonoidHom.comp_apply, Unitary.val_toUnits_apply, signMatrix_eq_diagonal]
          simpa [Unitary.conjStarAlgAut_star_apply] using
            Matrix.conjStarAlgAut_diagonal_eq_of_isDiag _ (star (unitaryTorusHom ι t))
              (by simp [Matrix.star_eq_conjTranspose, Matrix.isDiag_diagonal])),
        by
          rw [TauCeti.mem_unitarySubgroup_GL_iff_mem_unitaryGroup]
          simpa only [MonoidHom.comp_apply, Unitary.val_toUnits_apply] using
            (unitaryTorusHom ι t).property⟩

/-- The matrix underlying {lean}`TauCeti.Fock.diagTorusK ε t` is $`\operatorname{diag}(t)`. -/
@[simp]
theorem diagTorusK_val (t : ι → Circle) :
    ((diagTorusK ε t : GL ι ℂ) : Matrix ι ι ℂ) = Matrix.diagonal fun i ↦ (t i : ℂ) := by
  simp [diagTorusK]

/-! ### The norm and the character of a $`K`-type -/

/-- The product of principal minors $`m_w` is continuous on $`K_{\varepsilon}`: the general
continuity of $`m_w` on {lean}`GL ι ℂ` ({name}`Matrix.continuous_principalMinorProd`), restricted to
the subgroup. -/
theorem continuous_principalMinorProd_maxCompact (w : ι → ℤ) :
    Continuous fun k : maxCompact ε ↦ ((k : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd w :=
  (Matrix.continuous_principalMinorProd w).comp continuous_subtypeVal

/-- The squared $`L^2` norm $`\|m_w\|^2_K = \int_K |m_w(k)|^2 \, dk` of the product of principal
minors of weight {lean}`w` over the maximal compact subgroup $`K_{\varepsilon}`, for the Haar
probability measure {lean}`TauCeti.haarProb (TauCeti.Fock.maxCompact ε)`. -/
noncomputable def kTypeNormSq (w : ι → ℤ) : ℝ :=
  ∫ k : maxCompact ε, ‖((k : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd w‖ ^ 2
    ∂haarProb (maxCompact ε)

/-- The defining formula of {name}`TauCeti.Fock.kTypeNormSq`. -/
theorem kTypeNormSq_def (w : ι → ℤ) :
    kTypeNormSq ε w =
      ∫ k : maxCompact ε, ‖((k : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd w‖ ^ 2
        ∂haarProb (maxCompact ε) := by
  rw [kTypeNormSq]

/-- The squared $`L^2` norm of a $`K`-type is nonnegative. -/
theorem kTypeNormSq_nonneg (w : ι → ℤ) : 0 ≤ kTypeNormSq ε w := by
  rw [kTypeNormSq_def]
  exact integral_nonneg_of_ae (ae_of_all _ fun _ ↦ by positivity)

/-- The function $`k \mapsto \|m_w(k)\|^2` whose integral is {lean}`TauCeti.Fock.kTypeNormSq ε w` is
continuous on $`K_{\varepsilon}`. -/
theorem continuous_norm_principalMinorProd_sq_maxCompact (w : ι → ℤ) :
    Continuous fun k : maxCompact ε ↦
      ‖((k : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd w‖ ^ 2 :=
  ((continuous_principalMinorProd_maxCompact ε w).norm).pow 2

/-- The function $`k \mapsto \|m_w(k)\|^2` whose integral is {lean}`TauCeti.Fock.kTypeNormSq ε w` is
integrable for the Haar probability measure on $`K_{\varepsilon}`. -/
theorem integrable_norm_principalMinorProd_sq_maxCompact (w : ι → ℤ) :
    Integrable (fun k : maxCompact ε ↦
      ‖((k : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd w‖ ^ 2) (haarProb (maxCompact ε)) :=
  (continuous_norm_principalMinorProd_sq_maxCompact ε w).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- The squared $`L^2` norm $`\|m_w\|^2_K` of a $`K`-type on $`K_{\varepsilon}` is strictly
positive. -/
theorem kTypeNormSq_pos (w : ι → ℤ) : 0 < kTypeNormSq ε w := by
  rw [kTypeNormSq_def]
  -- `‖m_w‖ ^ 2` is continuous, nonnegative, and equal to `1` at the identity.
  exact integral_pos_of_integrable_nonneg_ne_zero (x := 1)
    (continuous_norm_principalMinorProd_sq_maxCompact ε w)
    (integrable_norm_principalMinorProd_sq_maxCompact ε w)
    (fun _ ↦ sq_nonneg _) (by simp [Matrix.principalMinorProd_one])

/-- The squared $`L^2` norm $`\|m_w\|^2_K` of a $`K`-type on $`K_{\varepsilon}` is at most $`1`. -/
theorem kTypeNormSq_le_one (w : ι → ℤ) : kTypeNormSq ε w ≤ 1 := by
  rw [kTypeNormSq_def]
  calc ∫ k : maxCompact ε, ‖((k : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd w‖ ^ 2
        ∂haarProb (maxCompact ε)
      ≤ ∫ _k : maxCompact ε, (1 : ℝ) ∂haarProb (maxCompact ε) :=
        integral_mono (integrable_norm_principalMinorProd_sq_maxCompact ε w)
          (integrable_const _) fun k ↦ pow_le_one₀ (norm_nonneg _)
            (norm_principalMinorProd_le_one_of_mem_unitaryGroup
              (mem_unitarySubgroup_GL_iff_mem_unitaryGroup.mp
                ((mem_maxCompact_iff ε).mp k.property).2) w)
    _ = 1 := by simp

/-- The character $`\chi_w` of a $`K`-type of weight {lean}`w`: the conjugation average of the
product of principal minors $`m_w` over $`K_{\varepsilon}`, divided by $`\|m_w\|^2_K`. It is a
continuous class function on $`K_{\varepsilon}` ({forward}`TauCeti.Fock.kTypeChar_conj`). -/
noncomputable def kTypeChar (w : ι → ℤ) : C(maxCompact ε, ℂ) where
  toFun g := (∫ y : maxCompact ε,
    (((y⁻¹ * g * y : maxCompact ε) : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd w
      ∂haarProb (maxCompact ε)) / (kTypeNormSq ε w : ℂ)
  continuous_toFun := by
    have hconj : Continuous fun p : maxCompact ε × maxCompact ε ↦ p.2⁻¹ * p.1 * p.2 :=
      ((continuous_snd.inv).mul continuous_fst).mul continuous_snd
    have hjoint : Continuous fun p : maxCompact ε × maxCompact ε ↦
        (((p.2⁻¹ * p.1 * p.2 : maxCompact ε) : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd w :=
      (continuous_principalMinorProd_maxCompact ε w).comp hconj
    rw [← (haarProb (maxCompact ε)).restrict_univ]
    exact (continuous_parametric_integral_of_continuous hjoint isCompact_univ).div_const _

/-- The defining formula of {name}`TauCeti.Fock.kTypeChar`. -/
theorem kTypeChar_apply (w : ι → ℤ) (g : maxCompact ε) :
    kTypeChar ε w g = (∫ y : maxCompact ε,
      (((y⁻¹ * g * y : maxCompact ε) : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd w
        ∂haarProb (maxCompact ε)) / (kTypeNormSq ε w : ℂ) := by
  rw [kTypeChar]
  rfl

/-- The character $`\chi_w` is a class function on $`K_{\varepsilon}`: it is invariant under
conjugation, by the left invariance of the Haar probability measure under the substitution
$`y \mapsto y \cdot z`. -/
theorem kTypeChar_conj (w : ι → ℤ) (g y : maxCompact ε) :
    kTypeChar ε w (y⁻¹ * g * y) = kTypeChar ε w g := by
  have key : ∀ z : maxCompact ε,
      (z⁻¹ * (y⁻¹ * g * y) * z) = ((y * z)⁻¹ * g * (y * z)) := fun z ↦ by group
  rw [kTypeChar_apply, kTypeChar_apply]
  congr 1
  simp_rw [key]
  exact integral_mul_left_eq_self (μ := haarProb (maxCompact ε))
    (fun u : maxCompact ε ↦
      (((u⁻¹ * g * u : maxCompact ε) : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd w) y

end TauCeti.Fock
