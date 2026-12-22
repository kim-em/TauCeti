/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Killing
public import TauCeti.Algebra.Lie.CartanInvolution.Matrix
public import TauCeti.Algebra.Lie.Unitary
import Mathlib.Data.Matrix.Basis
import TauCeti.Algebra.Lie.IndefiniteUnitary
import TauCeti.Algebra.Lie.InvariantForm.Positive
import TauCeti.Algebra.Lie.Killing.Perfect
import TauCeti.Algebra.Lie.Solvable.Basic
import TauCeti.LinearAlgebra.Complex.Module
import scripts.DocRoles

set_option doc.verso true

/-!
# The Killing form, centre and derived algebra of $`\mathfrak{u}(n)`

Let $`\mathfrak{u}(n)`, that is {name}`TauCeti.unitaryLieAlgebra` applied to $`\iota`, be the real
Lie algebra of skew-Hermitian $`n \times n` complex matrices, $`n = \operatorname{card} \iota`, the
Lie algebra of the unitary group $`U(n)`. This file computes the Lie-algebra data that the
decomposition of a compact connected Lie group into a torus and a compact semisimple factor reads
off, for $`G = U(n)`:

* the centre of $`\mathfrak{u}(n)` is the line $`i\mathbb{R} \cdot 1` of imaginary scalar matrices
  ({forward}`TauCeti.mem_center_unitaryLieAlgebra_iff`);
* the derived algebra $`[\mathfrak{u}(n), \mathfrak{u}(n)]` is $`\mathfrak{su}(n)`, the trace-free
  skew-Hermitian matrices ({forward}`TauCeti.mem_derivedSeries_one_unitaryLieAlgebra_iff`), and
  $`\mathfrak{u}(n)` is the direct sum of the two
  ({forward}`TauCeti.isCompl_center_derivedSeries_one_unitaryLieAlgebra`);
* the Killing form is $`\kappa(X, Y) = \operatorname{Re} (2 n tr(X Y) - 2 tr X tr Y)`
  ({forward}`TauCeti.killingForm_unitaryLieAlgebra_apply`);
* it is negative semidefinite ({forward}`TauCeti.killingForm_unitaryLieAlgebra_self_nonpos`), with
  kernel exactly the centre ({forward}`TauCeti.killingForm_unitaryLieAlgebra_self_eq_zero_iff`): it
  vanishes at $`X = i \cdot 1`, where $`2 n tr(X^2) - 2 (tr X)^2 = -2 n^2 + 2 n^2 = 0`, and is
  negative at every noncentral $`X` ({forward}`TauCeti.killingForm_unitaryLieAlgebra_self_neg`);
* under the trace pairing $`\langle H, X\rangle = -i tr(H X)` ({name}`TauCeti.unitaryTracePairing`),
  the centre and $`\mathfrak{su}(n)` are orthogonal: a Hermitian $`H` pairs to zero with the centre
  exactly when it is traceless
  ({forward}`TauCeti.unitaryTracePairing_mem_dualAnnihilator_center_iff`), and with
  $`\mathfrak{su}(n)` exactly when it is a real scalar $`c \cdot 1`
  ({forward}`TauCeti.unitaryTracePairing_mem_dualAnnihilator_derivedSeries_iff`). For the latter, if
  $`\langle H, \cdot\rangle` vanishes on $`\mathfrak{su}(n)`, then
  $`\langle H, [X, Y]\rangle = \langle[H, X], Y\rangle = 0` for all $`X, Y \in \mathfrak{u}(n)`,
  where $`[H, X]` is Hermitian, so $`i H` is central.

Reindexing along $`\iota \simeq \iota \oplus \emptyset` identifies $`\mathfrak{u}(n)` with the
indefinite unitary Lie algebra $`\mathfrak{u}(n, 0)`, whose Killing form is
{name}`TauCeti.killingForm_indefiniteUnitaryLieAlgebra_apply`. Its trace-free part
$`\mathfrak{su}(n, 0)` has nondegenerate Killing form, hence is perfect
({name}`TauCeti.derivedSeries_one_eq_top_of_isKilling`), which gives
$`\mathfrak{su}(n) \subseteq [\mathfrak{u}(n), \mathfrak{u}(n)]`; the reverse inclusion holds
because commutators are trace-free.

The sign of the Killing form comes from the positive-definite invariant form
$`\operatorname{Re} \operatorname{tr}(X Y^{\mathsf{H}})` ({name}`LieSubalgebra.reTraceForm`) on
$`\mathfrak{u}(n)`: for such a form, $`\operatorname{ad}(X)` is skew-adjoint, so
$`tr((ad X)^2) \le 0` with equality exactly when $`\operatorname{ad}(X) = 0`
({name}`LinearMap.BilinForm.killingForm_self_nonpos_of_posDef`,
{name}`LinearMap.BilinForm.killingForm_self_eq_zero_iff_of_posDef`). The centre is computed
directly: a matrix commuting with every skew-Hermitian matrix commutes with every matrix, since
every matrix is $`-i (i \mathfrak{R} M) + i \mathfrak{I} M` with $`i \mathfrak{R} M` and
$`i \mathfrak{I} M` skew-Hermitian ({name}`TauCeti.commute_of_forall_mem_skewAdjoint_commute`), so
it is scalar ({name}`Matrix.mem_range_scalar_of_commute_single`), and a skew-Hermitian scalar is
imaginary.

Compactness of $`U(n)` is what makes the Killing form semidefinite: on the Lie algebra
$`\mathfrak{sl}(2, \mathbb{R})` of the noncompact $`\operatorname{SL}(2, \mathbb{R})`, the Killing
form is positive at $`\operatorname{diag}(1, -1)`.

## Main results

* {forward}`TauCeti.lieInvariant_reTraceForm_unitaryLieAlgebra`: the trace form
  $`\operatorname{Re} \operatorname{tr}(X Y^{\mathsf{H}})` is invariant.
* {forward}`TauCeti.killingForm_unitaryLieAlgebra_apply`: the Killing form of $`\mathfrak{u}(n)`.
* {forward}`TauCeti.mem_center_unitaryLieAlgebra_iff`: the centre of $`\mathfrak{u}(n)` is
  $`i\mathbb{R} \cdot 1`.
* {forward}`TauCeti.mem_derivedSeries_one_unitaryLieAlgebra_iff`: the derived algebra of
  $`\mathfrak{u}(n)` is $`\mathfrak{su}(n)`.
* {forward}`TauCeti.isCompl_center_derivedSeries_one_unitaryLieAlgebra`:
  $`\mathfrak{u}(n) = i\mathbb{R} \cdot 1 \oplus \mathfrak{su}(n)`.
* {forward}`TauCeti.killingForm_unitaryLieAlgebra_self_nonpos`,
  {forward}`TauCeti.killingForm_unitaryLieAlgebra_self_eq_zero_iff`,
  {forward}`TauCeti.killingForm_unitaryLieAlgebra_self_neg`: the Killing form of $`\mathfrak{u}(n)`
  is negative semidefinite with kernel the centre.
* {forward}`TauCeti.unitaryTracePairing_mem_dualAnnihilator_center_iff`,
  {forward}`TauCeti.unitaryTracePairing_mem_dualAnnihilator_derivedSeries_iff`: the covectors
  vanishing on the centre are the traceless Hermitian matrices, and those vanishing on
  $`\mathfrak{su}(n)` are the real scalars.

## References

* E. Meinrenken, _Lie groups and Lie algebras_, lecture notes, Proposition 8.33.
* T. Bröcker, T. tom Dieck, _Representations of Compact Lie Groups_, Graduate Texts in
  Mathematics 98, Springer, 1985, Chapter V.
* A. W. Knapp, _Lie Groups Beyond an Introduction_, second edition, Progress in Mathematics 140,
  Birkhäuser, 2002, Chapter I.
-/

public section

noncomputable section

open LieAlgebra LieAlgebra.Orthogonal Matrix Complex

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Reindexing along {lean}`ι ≃ ι ⊕ Empty`, as an isomorphism of real algebras. -/
private def reindexSumEmpty : Matrix ι ι ℂ ≃ₐ[ℝ] Matrix (ι ⊕ Empty) (ι ⊕ Empty) ℂ :=
  reindexAlgEquiv ℝ ℂ (Equiv.sumEmpty ι Empty).symm

private theorem map_unitaryLieAlgebra :
    (unitaryLieAlgebra ι).map (reindexSumEmpty (ι := ι)).toLieEquiv.toLieHom =
      indefiniteUnitaryLieAlgebra ι Empty := by
  ext Y
  simp only [LieSubalgebra.mem_map, mem_indefiniteUnitaryLieAlgebra_iff,
    indefiniteDiagonal_of_isEmpty, Matrix.mul_one, Matrix.one_mul]
  constructor
  · rintro ⟨X, hX, rfl⟩
    rw [mem_unitaryLieAlgebra_iff] at hX
    simp [reindexSumEmpty, hX, submatrix_neg]
  · intro hY
    refine ⟨reindexSumEmpty.symm Y, ?_, by simp⟩
    rw [mem_unitaryLieAlgebra_iff]
    simp [reindexSumEmpty, hY, submatrix_neg]

/-- $`\mathfrak{u}(n)` is $`\mathfrak{u}(n, 0)`. -/
private def unitaryLieAlgebraEquivIndefinite :
    unitaryLieAlgebra ι ≃ₗ⁅ℝ⁆ indefiniteUnitaryLieAlgebra ι Empty :=
  (reindexSumEmpty (ι := ι)).toLieEquiv.ofSubalgebras _ _ map_unitaryLieAlgebra

omit [DecidableEq ι] in
private theorem trace_reindexSumEmpty (X : Matrix ι ι ℂ) :
    (reindexSumEmpty X).trace = X.trace := by
  simp [reindexSumEmpty, Matrix.trace, Fintype.sum_sum_type]

/-- *The Killing form of $`\mathfrak{u}(n)`* is the real part of that of
$`\mathfrak{gl}_n(\mathbb{C})`: $`\kappa(X, Y) = \operatorname{Re} (2 n tr(X Y) - 2 tr X tr Y)` for
$`n = \operatorname{card} \iota`. -/
theorem killingForm_unitaryLieAlgebra_apply (X Y : unitaryLieAlgebra ι) :
    killingForm ℝ (unitaryLieAlgebra ι) X Y =
      (2 * Fintype.card ι * ((X : Matrix ι ι ℂ) * Y).trace -
        2 * (X : Matrix ι ι ℂ).trace * (Y : Matrix ι ι ℂ).trace).re := by
  rw [← killingForm_of_equiv_apply unitaryLieAlgebraEquivIndefinite,
    killingForm_indefiniteUnitaryLieAlgebra_apply]
  simp only [unitaryLieAlgebraEquivIndefinite, LieEquiv.ofSubalgebras_apply,
    AlgEquiv.toLieEquiv_apply, ← map_mul, trace_reindexSumEmpty, Fintype.card_sum,
    Fintype.card_empty, add_zero]

/-! ### The centre -/

/-- A scalar matrix of $`\mathfrak{u}(n)` is central. -/
private theorem mem_center_of_coe_eq_smul_one {X : unitaryLieAlgebra ι} {c : ℂ}
    (h : (X : Matrix ι ι ℂ) = c • 1) : X ∈ center ℝ (unitaryLieAlgebra ι) := by
  rw [LieModule.mem_maxTrivSubmodule]
  intro Y
  ext1
  simp [LieSubalgebra.coe_bracket, Ring.lie_def, h]

/-- *The centre of $`\mathfrak{u}(n)`* is the line $`i\mathbb{R} \cdot 1` of imaginary scalar
matrices. -/
theorem mem_center_unitaryLieAlgebra_iff {X : unitaryLieAlgebra ι} :
    X ∈ center ℝ (unitaryLieAlgebra ι) ↔ ∃ t : ℝ, (X : Matrix ι ι ℂ) = (t * I) • 1 := by
  refine ⟨fun h ↦ ?_, fun ⟨t, ht⟩ ↦ mem_center_of_coe_eq_smul_one ht⟩
  rw [LieModule.mem_maxTrivSubmodule] at h
  have hc (Y : Matrix ι ι ℂ) (hY : Y ∈ skewAdjoint (Matrix ι ι ℂ)) : Commute Y X := by
    have := congrArg Subtype.val (h ⟨Y, mem_unitaryLieAlgebra_iff.2 (skewAdjoint.mem_iff.1 hY)⟩)
    exact (by simpa [LieSubalgebra.coe_bracket, Ring.lie_def, sub_eq_zero] using this :
      Y * X = X * Y)
  obtain ⟨c, hcX⟩ := mem_range_scalar_of_commute_single fun _ _ _ ↦
    commute_of_forall_mem_skewAdjoint_commute hc _
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i⟩⟩
  · exact ⟨0, Subsingleton.elim _ _⟩
  have hX := congrFun (congrFun (mem_unitaryLieAlgebra_iff.1 X.property) i) i
  rw [← hcX] at hX
  simp only [conjTranspose_apply, scalar_apply, diagonal_apply_eq] at hX
  refine ⟨c.im, ?_⟩
  rw [← hcX, scalar_apply, ← smul_one_eq_diagonal]
  congr 1
  apply Complex.ext <;> simp [Complex.ext_iff] at hX ⊢
  linarith

/-! ### The derived algebra -/

/-- *The derived algebra of $`\mathfrak{u}(n)`* is $`\mathfrak{su}(n)`, the trace-free matrices of
$`\mathfrak{u}(n)`. -/
theorem mem_derivedSeries_one_unitaryLieAlgebra_iff {X : unitaryLieAlgebra ι} :
    X ∈ derivedSeries ℝ (unitaryLieAlgebra ι) 1 ↔ (X : Matrix ι ι ℂ).trace = 0 := by
  constructor
  · intro hX
    rw [← LieSubmodule.mem_toSubmodule, ← LieIdeal.toLieSubalgebra_toSubmodule,
      coe_derivedSeries_one_eq] at hX
    induction hX using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, b, rfl⟩ := hx
      rw [LieSubalgebra.coe_bracket]
      exact matrix_trace_commutator_zero _ _ _ _
    | zero => simp
    | add x y _ _ hx hy => simp [trace_add, hx, hy]
    | smul r x _ hx => simp [trace_smul, hx]
  · intro h
    let f : specialIndefiniteUnitaryLieAlgebra ι Empty →ₗ⁅ℝ⁆ unitaryLieAlgebra ι :=
      unitaryLieAlgebraEquivIndefinite.symm.toLieHom.comp
        (LieSubalgebra.inclusion (specialIndefiniteUnitaryLieAlgebra_le (p := ι) (q := Empty)))
    let Y : specialIndefiniteUnitaryLieAlgebra ι Empty :=
      ⟨unitaryLieAlgebraEquivIndefinite X, mem_specialIndefiniteUnitaryLieAlgebra_iff.2
        ⟨(unitaryLieAlgebraEquivIndefinite X).property, by
          simpa [unitaryLieAlgebraEquivIndefinite, trace_reindexSumEmpty] using h⟩⟩
    have hY : Y ∈ derivedSeries ℝ (specialIndefiniteUnitaryLieAlgebra ι Empty) 1 := by
      rw [derivedSeries_one_eq_top_of_isKilling]
      exact LieSubmodule.mem_top _
    have hfY : f Y = X := by
      simp [f, Y, LieSubalgebra.inclusion_apply]
    exact hfY ▸ LieIdeal.derivedSeries_map_le (f := f) 1 (LieIdeal.mem_map hY)

/-! ### The sign of the Killing form -/

/-- *The trace form $`\operatorname{Re} \operatorname{tr}(X Y^{\mathsf{H}})` is invariant on
$`\mathfrak{u}(n)`*, since {forward_lean}`ad X` has adjoint
$`\operatorname{ad}(X^{\mathsf{H}}) = -\operatorname{ad}(X)`. -/
theorem lieInvariant_reTraceForm_unitaryLieAlgebra :
    (unitaryLieAlgebra ι).reTraceForm.lieInvariant (unitaryLieAlgebra ι) := by
  intro X Y Z
  have hX : (X : Matrix ι ι ℂ)ᴴ ∈ unitaryLieAlgebra ι := by
    rw [conjTranspose_coe_unitaryLieAlgebra]
    exact neg_mem X.property
  have h := (unitaryLieAlgebra ι).isAdjointPair_reTraceForm_ad X hX Y Z
  rwa [show (⟨_, hX⟩ : unitaryLieAlgebra ι) = -X from
    Subtype.ext (conjTranspose_coe_unitaryLieAlgebra X), ad_apply, ad_apply, neg_lie,
    map_neg] at h

/-- *The Killing form of $`\mathfrak{u}(n)` is negative semidefinite.* -/
theorem killingForm_unitaryLieAlgebra_self_nonpos (X : unitaryLieAlgebra ι) :
    killingForm ℝ (unitaryLieAlgebra ι) X X ≤ 0 :=
  LinearMap.BilinForm.killingForm_self_nonpos_of_posDef _
    (unitaryLieAlgebra ι).isSymm_reTraceForm
    (unitaryLieAlgebra ι).posDef_reTraceForm lieInvariant_reTraceForm_unitaryLieAlgebra X

/-- *The kernel of the Killing form of $`\mathfrak{u}(n)` is its centre*: $`\kappa(X, X) = 0`
exactly when {lean}`X` lies in the centre $`i\mathbb{R} \cdot 1`
({name}`TauCeti.mem_center_unitaryLieAlgebra_iff`). -/
@[simp]
theorem killingForm_unitaryLieAlgebra_self_eq_zero_iff {X : unitaryLieAlgebra ι} :
    killingForm ℝ (unitaryLieAlgebra ι) X X = 0 ↔ X ∈ center ℝ (unitaryLieAlgebra ι) :=
  LinearMap.BilinForm.killingForm_self_eq_zero_iff_of_posDef _
    (unitaryLieAlgebra ι).isSymm_reTraceForm
    (unitaryLieAlgebra ι).posDef_reTraceForm lieInvariant_reTraceForm_unitaryLieAlgebra X

/-- The Killing form of $`\mathfrak{u}(n)` is strictly negative off the centre. -/
theorem killingForm_unitaryLieAlgebra_self_neg {X : unitaryLieAlgebra ι}
    (hX : X ∉ center ℝ (unitaryLieAlgebra ι)) : killingForm ℝ (unitaryLieAlgebra ι) X X < 0 :=
  LinearMap.BilinForm.killingForm_self_neg_of_posDef_of_notMem_center _
    (unitaryLieAlgebra ι).isSymm_reTraceForm
    (unitaryLieAlgebra ι).posDef_reTraceForm lieInvariant_reTraceForm_unitaryLieAlgebra X hX

/-- *$`\mathfrak{u}(n) = \mathfrak{z} \oplus [\mathfrak{u}(n), \mathfrak{u}(n)]`*: the centre
$`i\mathbb{R} \cdot 1` and the derived algebra $`\mathfrak{su}(n)` of $`\mathfrak{u}(n)` are
complementary. -/
theorem isCompl_center_derivedSeries_one_unitaryLieAlgebra :
    IsCompl (center ℝ (unitaryLieAlgebra ι)) (derivedSeries ℝ (unitaryLieAlgebra ι) 1) :=
  LinearMap.BilinForm.isCompl_center_derivedSeries_one_of_anisotropic _
    (unitaryLieAlgebra ι).isSymm_reTraceForm.isRefl
    (unitaryLieAlgebra ι).posDef_reTraceForm.anisotropic
    lieInvariant_reTraceForm_unitaryLieAlgebra

/-! ### The centre and the derived algebra under the trace pairing -/

/-- *The trace pairing with a central element*: for $`X = i s \cdot 1` in the centre of
$`\mathfrak{u}(n)`,
$`\langle H, X\rangle = -i \operatorname{tr}(H (i s \cdot 1)) = s \operatorname{tr} H`. -/
theorem unitaryTracePairing_apply_of_coe_eq_smul_one (H : selfAdjoint.submodule ℝ (Matrix ι ι ℂ))
    {X : unitaryLieAlgebra ι} {s : ℝ} (hX : (X : Matrix ι ι ℂ) = ((s : ℂ) * I) • 1) :
    unitaryTracePairing ι H X = s * ((H : Matrix ι ι ℂ).trace).re := by
  rw [unitaryTracePairing_apply, hX, Matrix.mul_smul, Matrix.mul_one, trace_smul, smul_eq_mul,
    show -I * ((s : ℂ) * I * (H : Matrix ι ι ℂ).trace) = s * (H : Matrix ι ι ℂ).trace by
      linear_combination (-(s : ℂ) * (H : Matrix ι ι ℂ).trace) * I_sq, re_ofReal_mul]

/-- *The covectors vanishing on the centre are the traceless Hermitian matrices.* A Hermitian matrix
{lean}`H` pairs to zero with the centre $`i\mathbb{R} \cdot 1` of $`\mathfrak{u}(n)` exactly when
$`\operatorname{tr} H = 0`. So under the trace pairing the dual of $`\mathfrak{su}(n)` is the space
of traceless Hermitian matrices. -/
theorem unitaryTracePairing_mem_dualAnnihilator_center_iff
    (H : selfAdjoint.submodule ℝ (Matrix ι ι ℂ)) :
    unitaryTracePairing ι H ∈ (center ℝ (unitaryLieAlgebra ι)).toSubmodule.dualAnnihilator ↔
      (H : Matrix ι ι ℂ).trace = 0 := by
  rw [Submodule.mem_dualAnnihilator]
  refine ⟨fun h ↦ ?_, fun h X hX ↦ ?_⟩
  · -- Pair with the central element `i · 1`.
    have hI : (((1 : ℝ) : ℂ) * I) • (1 : Matrix ι ι ℂ) ∈ unitaryLieAlgebra ι := by
      simp [mem_unitaryLieAlgebra_iff]
    have h1 := h ⟨_, hI⟩ (mem_center_of_coe_eq_smul_one rfl)
    rw [unitaryTracePairing_apply_of_coe_eq_smul_one H rfl, one_mul] at h1
    -- The trace of the Hermitian matrix `H` is real.
    have hstar : star (H : Matrix ι ι ℂ).trace = (H : Matrix ι ι ℂ).trace := by
      rw [← trace_conjTranspose,
        (H.property : IsSelfAdjoint (H : Matrix ι ι ℂ)).isHermitian.eq]
    exact Complex.ext h1 (conj_eq_iff_im.mp hstar)
  · obtain ⟨s, hs⟩ := mem_center_unitaryLieAlgebra_iff.mp hX
    rw [unitaryTracePairing_apply_of_coe_eq_smul_one H hs, h, zero_re, mul_zero]

/-- *The covectors vanishing on $`\mathfrak{su}(n)` are the real scalar matrices.* A Hermitian
matrix {lean}`H` pairs to zero with every element of the derived algebra
$`[\mathfrak{u}(n), \mathfrak{u}(n)] = \mathfrak{su}(n)` exactly when $`H = c \cdot 1` for a real
number $`c`. So the centre $`i\mathbb{R} \cdot 1` of $`\mathfrak{u}(n)`, read through the trace
pairing as the line $`\mathbb{R} \cdot 1`, is orthogonal to $`\mathfrak{su}(n)`, and nothing else
is.
-/
theorem unitaryTracePairing_mem_dualAnnihilator_derivedSeries_iff
    (H : selfAdjoint.submodule ℝ (Matrix ι ι ℂ)) :
    unitaryTracePairing ι H ∈
        (derivedSeries ℝ (unitaryLieAlgebra ι) 1).toSubmodule.dualAnnihilator ↔
      ∃ c : ℝ, (H : Matrix ι ι ℂ) = (c : ℂ) • 1 := by
  rw [Submodule.mem_dualAnnihilator]
  refine ⟨fun h ↦ ?_, fun ⟨c, hc⟩ X hX ↦ ?_⟩
  · -- For `X ∈ 𝔲(n)`, `⁅X, ⟨H, ·⟩⁆ Y = -⟨H, [X, Y]⟩ = 0` for every `Y`, so `X` commutes with `H`.
    have hcomm (X : unitaryLieAlgebra ι) : (H : Matrix ι ι ℂ) * X = X * H :=
      (mem_lieAnnihilator_unitaryTracePairing_iff.mp ((mem_lieAnnihilator ℝ _).mpr
        (LinearMap.ext fun Y ↦ by
          rw [Module.Dual.lie_apply, h _ (lie_mem_derivedSeries_one X Y), neg_zero,
            LinearMap.zero_apply]))).symm
    -- So `i H` is central in `𝔲(n)`, hence `i H = i c · 1` for a real `c`.
    have hiH : (unitaryLieAlgebraEquivSelfAdjoint ι).symm H ∈ center ℝ (unitaryLieAlgebra ι) := by
      rw [LieModule.mem_maxTrivSubmodule]
      intro Y
      ext1
      simp [LieSubalgebra.coe_bracket, Ring.lie_def, hcomm Y]
    obtain ⟨c, hc⟩ := mem_center_unitaryLieAlgebra_iff.mp hiH
    rw [coe_unitaryLieAlgebraEquivSelfAdjoint_symm_apply] at hc
    refine ⟨c, (smul_right_inj I_ne_zero).mp ?_⟩
    rw [hc, smul_smul, mul_comm]
  · rw [unitaryTracePairing_apply, hc, Matrix.smul_mul, Matrix.one_mul, trace_smul,
      (mem_derivedSeries_one_unitaryLieAlgebra_iff).mp hX, smul_zero, mul_zero, zero_re]

end TauCeti
