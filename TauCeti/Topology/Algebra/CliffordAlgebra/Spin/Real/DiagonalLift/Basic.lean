/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Real.DiagonalLift.Basic
public import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.Real.Stabilization.Basic
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.Covering.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Topology and uniqueness of the compact real diagonal Spin lift

This module develops the topological properties of the compact real diagonal Spin lift
{name}`TauCeti.realCliffordSpinDiagonalLift` $`k`, a monoid homomorphism from
$`\operatorname{SO}(k)` to $`\operatorname{Spin}(k + k)`:

* *Continuity and closed embedding*: {forward_lean (ns := TauCeti)}`realCliffordSpinDiagonalLift k`
  is continuous and a closed topological embedding
  $`\operatorname{SO}(k) \to \operatorname{Spin}(k + k)`, and is bundled as the continuous
  monoid homomorphism
  {forward}`TauCeti.realCliffordSpinDiagonalLiftContinuousMonoidHom` $`k` from
  $`\operatorname{SO}(k)` to $`\operatorname{Spin}(k + k)`.
  Composing this bundled lift with continuous $`\operatorname{SO}(k)`-valued transition functions
  lifts doubled transition functions continuously to $`\operatorname{Spin}(k + k)`.
* *Carrier and matrix models*: transporting across the closed unit-group carrier equivalences of
  {module}`TauCeti.Topology.Algebra.CliffordAlgebra.Spin.Real.Projection` gives the continuous
  carrier lift {forward_lean}`TauCeti.realCliffordSpecialOrthogonalRangeDiagonalLift k` out of the
  closed image of $`\operatorname{SO}(k)` in $`\operatorname{GL}(k, \mathbb{R})`, and precomposing
  with
  {forward_lean}`TauCeti.QuadraticMap.matrixSpecialOrthogonalContinuousMulEquivRealCliffordForm k`
  gives the matrix-group lift
  {forward}`TauCeti.matrixSpecialOrthogonalSpinDiagonalLift` $`k`, a continuous monoid
  homomorphism from $`\operatorname{SO}(\operatorname{Fin} k, \mathbb{R})` to
  $`\operatorname{Spin}(k + k)`.
* *Uniqueness of continuous lifts*: any continuous map
  $`\operatorname{SO}(k) \to \operatorname{Spin}(k + k)` lifting
  $`g \mapsto \operatorname{diag}(g, g)` and sending $`1` to $`1` (in particular, any continuous
  homomorphism lifting $`g \mapsto \operatorname{diag}(g, g)`) equals
  {forward_lean (ns := TauCeti)}`realCliffordSpinDiagonalLift k`. In positive rank, any continuous
  lift without basepoint normalization equals either
  {forward_lean (ns := TauCeti)}`realCliffordSpinDiagonalLift k` or its left translate by $`-1`; in
  rank zero, $`\operatorname{Spin}(0)` is trivial and the continuous lift is unique.

For the closed full-turn coordinate-plane rotation loop under
{forward_lean (ns := TauCeti)}`realCliffordSpinDiagonalLift`, see
{module -checked}`TauCeti.Topology.Algebra.CliffordAlgebra.Spin.Real.DiagonalLift.Rotation`.

## Main definitions

* {forward}`TauCeti.realCliffordSpinDiagonalLiftContinuousMonoidHom`: the bundled continuous
  homomorphism from $`\operatorname{SO}(k)` to $`\operatorname{Spin}(k + k)`.
* {forward}`TauCeti.realCliffordSpecialOrthogonalRangeDiagonalLift`: the continuous diagonal lift
  from the closed image of $`\operatorname{SO}(k)` in $`\operatorname{GL}(k, \mathbb{R})` to the
  closed Clifford-unit range carrier of $`\operatorname{Spin}(k + k)`.
* {forward}`TauCeti.matrixSpecialOrthogonalSpinDiagonalLift`: the continuous diagonal lift from the
  matrix group {forward_lean}`Matrix.specialOrthogonalGroup (Fin k) ℝ` to
  $`\operatorname{Spin}(k + k)`.

## Main results

* {forward}`TauCeti.continuous_realCliffordSpinDiagonalLift`,
  {forward}`TauCeti.isClosedEmbedding_realCliffordSpinDiagonalLift`, and
  {forward}`TauCeti.isEmbedding_realCliffordSpinDiagonalLift`: continuity and closed-embedding
  properties.
* {forward}`TauCeti.realCliffordSpinToSpecialOrthogonalRange_comp_diagonalLift`: compatibility of
  the closed unit-range diagonal lift with
  {name (full := TauCeti.CliffordAlgebra.realCliffordSpinToSpecialOrthogonalRange)}`realCliffordSpinToSpecialOrthogonalRange`.
* {forward}`TauCeti.coe_symm_spinToSpecialOrthogonal_matrixSpecialOrthogonalSpinDiagonalLift`:
  matrix-coordinate projection formula for
  {forward (full := TauCeti.matrixSpecialOrthogonalSpinDiagonalLift)}`matrixSpecialOrthogonalSpinDiagonalLift`.
* {forward}`TauCeti.eq_realCliffordSpinDiagonalLift_of_continuous_lift`,
  {forward}`TauCeti.eq_or_eq_negOne_mul_realCliffordSpinDiagonalLift_of_continuous_lift`, and
  {forward}`TauCeti.eq_realCliffordSpinDiagonalLift_of_continuous_monoidHom_lift`: uniqueness of
  continuous and homomorphic diagonal lifts.

## References

* H. B. Lawson and M.-L. Michelsohn, _Spin Geometry_ (1989), Chapter I, §§2 and 6.
* A. Hatcher, _Algebraic Topology_ (2002), Proposition 1.34 (uniqueness of lifts).
-/

public section

namespace TauCeti

open _root_.CliffordAlgebra TauCeti.CliffordAlgebra TauCeti.QuadraticMap

noncomputable section

/-! ### Continuity and closed embedding -/

/-- *The compact real diagonal Spin lift $`\operatorname{SO}(k) \to \operatorname{Spin}(k + k)` is
continuous.* -/
@[fun_prop]
theorem continuous_realCliffordSpinDiagonalLift (k : ℕ) :
    Continuous (realCliffordSpinDiagonalLift k) := by
  have hquot : Topology.IsQuotientMap (spinToSpecialOrthogonal (realCliffordForm k 0)) :=
    Topology.IsQuotientMap.of_surjective_continuous
      (spinToSpecialOrthogonal_surjective_of_posDef _ (posDef_realCliffordForm_zero k))
      (continuous_spinToSpecialOrthogonal_pi (realCliffordForm k 0))
  refine hquot.continuous_iff.mpr ?_
  have hdiag : Continuous fun x : realCliffordSpinGroupZero k ↦
      realCliffordSpinBlockSum k k (x, x) :=
    (continuous_realCliffordSpinBlockSum k k).comp (continuous_id.prodMk continuous_id)
  exact hdiag.congr fun x ↦ (realCliffordSpinDiagonalLift_spinToSpecialOrthogonal k x).symm

/-- *The compact real diagonal Spin lift $`\operatorname{SO}(k) \to \operatorname{Spin}(k + k)` is a
closed embedding.* -/
theorem isClosedEmbedding_realCliffordSpinDiagonalLift (k : ℕ) :
    Topology.IsClosedEmbedding (realCliffordSpinDiagonalLift k) :=
  (continuous_realCliffordSpinDiagonalLift k).isClosedEmbedding
    (realCliffordSpinDiagonalLift_injective k)

/-- *The compact real diagonal Spin lift $`\operatorname{SO}(k) \to \operatorname{Spin}(k + k)` is a
topological embedding.* -/
theorem isEmbedding_realCliffordSpinDiagonalLift (k : ℕ) :
    Topology.IsEmbedding (realCliffordSpinDiagonalLift k) :=
  (isClosedEmbedding_realCliffordSpinDiagonalLift k).isEmbedding

/-- *The compact real diagonal Spin lift, bundled as a continuous homomorphism.* -/
def realCliffordSpinDiagonalLiftContinuousMonoidHom (k : ℕ) :
    QuadraticMap.specialOrthogonalGroup (realCliffordForm k 0) →ₜ*
      realCliffordSpinGroupZero (k + k) :=
  ⟨realCliffordSpinDiagonalLift k, continuous_realCliffordSpinDiagonalLift k⟩

/-- The underlying monoid homomorphism of {name}`realCliffordSpinDiagonalLiftContinuousMonoidHom`.
-/
@[simp]
theorem coeMonoidHom_realCliffordSpinDiagonalLiftContinuousMonoidHom (k : ℕ) :
    (realCliffordSpinDiagonalLiftContinuousMonoidHom k :
        QuadraticMap.specialOrthogonalGroup (realCliffordForm k 0) →*
          realCliffordSpinGroupZero (k + k)) =
      realCliffordSpinDiagonalLift k :=
  (rfl)

/-- Evaluating {name}`realCliffordSpinDiagonalLiftContinuousMonoidHom` applies
{name}`realCliffordSpinDiagonalLift`. -/
@[simp]
theorem realCliffordSpinDiagonalLiftContinuousMonoidHom_apply (k : ℕ)
    (g : QuadraticMap.specialOrthogonalGroup (realCliffordForm k 0)) :
    realCliffordSpinDiagonalLiftContinuousMonoidHom k g = realCliffordSpinDiagonalLift k g :=
  (rfl)

/-! ### Compatibility with closed unit-range carriers and matrix
$`\operatorname{SO}(\operatorname{Fin}(k), \mathbb{R})` -/

/-- *The compact diagonal Spin lift on the closed unit-range carriers*, mapping the closed image of
$`\operatorname{SO}(k)` in $`\operatorname{GL}(k, \mathbb{R})` into the closed
$`\operatorname{Spin}(k + k)` carrier in Clifford units. -/
def realCliffordSpecialOrthogonalRangeDiagonalLift (k : ℕ) :
    -- `realCliffordForm k 0` lives on `Fin (k + 0) → ℝ`, which is `Fin k → ℝ` by definition;
    -- stating the carrier over `Fin k → ℝ` matches `realCliffordSpinToSpecialOrthogonalRange`.
    MonoidHom.range (QuadraticMap.specialOrthogonalToGeneralLinear
        (show QuadraticForm ℝ (Fin k → ℝ) from realCliffordForm k 0)) →ₜ*
      MonoidHom.range (spinGroup.toUnits (Q := realCliffordForm (k + k) 0)) :=
  (realCliffordSpinContinuousMulEquivUnitsRange (k + k)).toContinuousMonoidHom.comp
    ((realCliffordSpinDiagonalLiftContinuousMonoidHom k).comp
      (realCliffordSpecialOrthogonalContinuousMulEquivRange k).symm.toContinuousMonoidHom)

/-- Evaluating {name}`realCliffordSpecialOrthogonalRangeDiagonalLift` transports
{name}`realCliffordSpinDiagonalLift` across the closed range equivalences. -/
@[simp]
theorem realCliffordSpecialOrthogonalRangeDiagonalLift_apply (k : ℕ)
    (u : MonoidHom.range (QuadraticMap.specialOrthogonalToGeneralLinear
      (show QuadraticForm ℝ (Fin k → ℝ) from realCliffordForm k 0))) :
    realCliffordSpecialOrthogonalRangeDiagonalLift k u =
      realCliffordSpinContinuousMulEquivUnitsRange (k + k)
        (realCliffordSpinDiagonalLift k
          ((realCliffordSpecialOrthogonalContinuousMulEquivRange k).symm u)) :=
  (rfl)

/-- *The closed unit-range diagonal lift commutes with
{name}`realCliffordSpinToSpecialOrthogonalRange`.* -/
@[simp]
theorem realCliffordSpinToSpecialOrthogonalRange_comp_diagonalLift (k : ℕ) :
    (realCliffordSpinToSpecialOrthogonalRange (k + k)).comp
        (realCliffordSpecialOrthogonalRangeDiagonalLift k) =
      (realCliffordSpecialOrthogonalRangeBlockSum k k).comp
        ((ContinuousMonoidHom.id _).prod (ContinuousMonoidHom.id _)) :=
  ContinuousMonoidHom.ext fun _ ↦ by simp

/-- *The compact diagonal Spin lift on the matrix group
$`\operatorname{SO}(\operatorname{Fin}(k), \mathbb{R})`, as a continuous monoid homomorphism to
$`\operatorname{Spin}(k + k)`.* -/
def matrixSpecialOrthogonalSpinDiagonalLift (k : ℕ) :
    _root_.Matrix.specialOrthogonalGroup (Fin k) ℝ →ₜ* realCliffordSpinGroupZero (k + k) :=
  (realCliffordSpinDiagonalLiftContinuousMonoidHom k).comp
    (matrixSpecialOrthogonalContinuousMulEquivRealCliffordForm k).toContinuousMonoidHom

/-- Evaluating {name}`matrixSpecialOrthogonalSpinDiagonalLift` converts the matrix to an isometry of
{lean}`realCliffordForm k 0` and applies {name}`realCliffordSpinDiagonalLift`. -/
@[simp]
theorem matrixSpecialOrthogonalSpinDiagonalLift_apply (k : ℕ)
    (A : _root_.Matrix.specialOrthogonalGroup (Fin k) ℝ) :
    matrixSpecialOrthogonalSpinDiagonalLift k A =
      realCliffordSpinDiagonalLift k
        (matrixSpecialOrthogonalContinuousMulEquivRealCliffordForm k A) :=
  (rfl)

/-- *The matrix-group diagonal Spin lift
$`\operatorname{SO}(\operatorname{Fin}(k), \mathbb{R}) \to \operatorname{Spin}(k + k)` is a closed
embedding.* -/
theorem isClosedEmbedding_matrixSpecialOrthogonalSpinDiagonalLift (k : ℕ) :
    Topology.IsClosedEmbedding (matrixSpecialOrthogonalSpinDiagonalLift k) :=
  (isClosedEmbedding_realCliffordSpinDiagonalLift k).comp
    (matrixSpecialOrthogonalContinuousMulEquivRealCliffordForm
      k).toHomeomorph.isClosedEmbedding

-- Not `@[simp]`: `matrixSpecialOrthogonalSpinDiagonalLift_apply` simplifies the inner argument.
/-- *{name}`matrixSpecialOrthogonalSpinDiagonalLift` acts diagonally by matrix-vector multiplication
on {lean}`Fin.append u v`.* -/
theorem spinVectorAction_matrixSpecialOrthogonalSpinDiagonalLift_append (k : ℕ)
    (A : _root_.Matrix.specialOrthogonalGroup (Fin k) ℝ) (u v : Fin k → ℝ) :
    spinVectorAction (realCliffordForm (k + k) 0) (matrixSpecialOrthogonalSpinDiagonalLift k A)
        (Fin.append u v : Fin (k + k) → ℝ) =
      Fin.append (_root_.Matrix.toLin' (A : _root_.Matrix (Fin k) (Fin k) ℝ) u)
        (_root_.Matrix.toLin' (A : _root_.Matrix (Fin k) (Fin k) ℝ) v) := by
  rw [matrixSpecialOrthogonalSpinDiagonalLift_apply,
    spinVectorAction_realCliffordSpinDiagonalLift_append,
    matrixSpecialOrthogonalContinuousMulEquivRealCliffordForm_apply,
    matrixSpecialOrthogonalContinuousMulEquivRealCliffordForm_apply]

-- Not `@[simp]`: `matrixSpecialOrthogonalContinuousMulEquivRealCliffordForm_symm_coe`,
-- `matrixSpecialOrthogonalSpinDiagonalLift_apply`, and
-- `spinToSpecialOrthogonal_realCliffordSpinDiagonalLift` simplify the LHS.
/-- Projecting {lean}`matrixSpecialOrthogonalSpinDiagonalLift k A` to $`\operatorname{SO}(k + k)`
and transporting back to the matrix group
$`\operatorname{SO}(\operatorname{Fin}(k + k), \mathbb{R})` gives
$`\begin{pmatrix} A & 0 \\ 0 & A \end{pmatrix}` reindexed along {name}`finSumFinEquiv`. -/
theorem coe_symm_spinToSpecialOrthogonal_matrixSpecialOrthogonalSpinDiagonalLift
    (k : ℕ) (A : _root_.Matrix.specialOrthogonalGroup (Fin k) ℝ) :
    (((matrixSpecialOrthogonalContinuousMulEquivRealCliffordForm (k + k)).symm
        (spinToSpecialOrthogonal (realCliffordForm (k + k) 0)
          (matrixSpecialOrthogonalSpinDiagonalLift k A)) :
        _root_.Matrix.specialOrthogonalGroup (Fin (k + k)) ℝ) :
        _root_.Matrix (Fin (k + k)) (Fin (k + k)) ℝ) =
      _root_.Matrix.reindex finSumFinEquiv finSumFinEquiv
        (_root_.Matrix.fromBlocks (A : _root_.Matrix (Fin k) (Fin k) ℝ) 0 0
          (A : _root_.Matrix (Fin k) (Fin k) ℝ)) := by
  rw [matrixSpecialOrthogonalContinuousMulEquivRealCliffordForm_symm_coe,
    matrixSpecialOrthogonalSpinDiagonalLift_apply,
    spinToSpecialOrthogonal_realCliffordSpinDiagonalLift]
  apply _root_.Matrix.toLin'.injective
  rw [Matrix.toLin'_apply' (LinearMap.toMatrix' _), LinearMap.mulVecLin_toMatrix']
  refine LinearMap.ext fun x ↦ ?_
  rw [← Fin.append_castAdd_natAdd (m := k) (n := k) (f := x), LinearEquiv.coe_toLinearMap]
  simp [realCliffordSpecialOrthogonalBlockSum_apply_append,
    _root_.Matrix.submatrix_mulVec_equiv, _root_.Matrix.fromBlocks_mulVec,
    Fin.append_comp_finSumFinEquiv, Fin.sumElim_comp_finSumFinEquiv_symm]

/-! ### Uniqueness of continuous lifts -/

/-- *Uniqueness of continuous normalized diagonal lifts*: any continuous map
$`\operatorname{SO}(k) \to \operatorname{Spin}(k + k)` lifting
$`g \mapsto \operatorname{diag}(g, g)` and sending $`1` to $`1` equals
{lean}`realCliffordSpinDiagonalLift k`. -/
theorem eq_realCliffordSpinDiagonalLift_of_continuous_lift (k : ℕ)
    {f : QuadraticMap.specialOrthogonalGroup (realCliffordForm k 0) →
      realCliffordSpinGroupZero (k + k)}
    (hf : Continuous f)
    (hlift : ∀ g, spinToSpecialOrthogonal (realCliffordForm (k + k) 0) (f g) =
      realCliffordSpecialOrthogonalBlockSum k k (g, g))
    (h1 : f 1 = 1) :
    f = realCliffordSpinDiagonalLift k := by
  refine (isCoveringMap_spinToSpecialOrthogonal_realCliffordForm_zero (k + k)).eq_of_comp_eq
    hf (continuous_realCliffordSpinDiagonalLift k) ?_ 1 (by rw [h1, map_one])
  funext g
  exact (hlift g).trans (spinToSpecialOrthogonal_realCliffordSpinDiagonalLift k g).symm

/-- *Classification of all continuous diagonal lifts in positive rank*: any continuous map
$`\operatorname{SO}(k) \to \operatorname{Spin}(k + k)` lifting
$`g \mapsto \operatorname{diag}(g, g)` equals either {lean}`realCliffordSpinDiagonalLift k` or its
translate by the central element $`-1`. -/
theorem eq_or_eq_negOne_mul_realCliffordSpinDiagonalLift_of_continuous_lift (k : ℕ) [NeZero k]
    {f : QuadraticMap.specialOrthogonalGroup (realCliffordForm k 0) →
      realCliffordSpinGroupZero (k + k)}
    (hf : Continuous f)
    (hlift : ∀ g, spinToSpecialOrthogonal (realCliffordForm (k + k) 0) (f g) =
      realCliffordSpecialOrthogonalBlockSum k k (g, g)) :
    f = realCliffordSpinDiagonalLift k ∨
      ∀ g, f g = spinGroup.negOne (realCliffordForm (k + k) 0)
        (nondegenerate_realCliffordForm (k + k) 0).ne_zero * realCliffordSpinDiagonalLift k g := by
  have hk : 0 < k + k := by have := NeZero.pos k; omega
  have : NeZero (k + k) := ⟨hk.ne'⟩
  -- `realCliffordForm (k + k) 0` lives on `Fin ((k + k) + 0) → ℝ`, which is `Fin (k + k) → ℝ`.
  have : Nontrivial (Fin ((k + k) + 0) → ℝ) := inferInstanceAs (Nontrivial (Fin (k + k) → ℝ))
  have hker : f 1 ∈ (spinToSpecialOrthogonal (realCliffordForm (k + k) 0)).ker := by
    rw [MonoidHom.mem_ker, hlift 1]
    exact map_one (realCliffordSpecialOrthogonalBlockSum k k)
  rcases (mem_ker_spinToSpecialOrthogonal_iff _ (nondegenerate_realCliffordForm (k + k) 0)
      (f 1)).mp hker with h1 | h1
  · exact Or.inl (eq_realCliffordSpinDiagonalLift_of_continuous_lift k hf hlift h1)
  · right
    set z := spinGroup.negOne (realCliffordForm (k + k) 0)
      (nondegenerate_realCliffordForm (k + k) 0).ne_zero
    have hzsq : z * z = 1 := Subtype.ext (by simp [z])
    have heq : (fun g ↦ z * f g) = realCliffordSpinDiagonalLift k :=
      eq_realCliffordSpinDiagonalLift_of_continuous_lift k (continuous_const.mul hf)
        (fun g ↦ by rw [map_mul, spinGroup.spinToSpecialOrthogonal_negOne, one_mul, hlift g])
        (by rw [h1, hzsq])
    intro g
    have hg := congrFun heq g
    calc
      f g = (z * z) * f g := by rw [hzsq, one_mul]
      _ = z * (z * f g) := mul_assoc z z (f g)
      _ = z * realCliffordSpinDiagonalLift k g := by rw [hg]

/-- *Uniqueness of continuous homomorphic diagonal lifts*: {name}`realCliffordSpinDiagonalLift` is
the unique continuous group homomorphism from $`\operatorname{SO}(k)` to
$`\operatorname{Spin}(k + k)` lifting $`g \mapsto \operatorname{diag}(g, g)`. -/
theorem eq_realCliffordSpinDiagonalLift_of_continuous_monoidHom_lift (k : ℕ)
    (f : QuadraticMap.specialOrthogonalGroup (realCliffordForm k 0) →ₜ*
      realCliffordSpinGroupZero (k + k))
    (hlift : ∀ g, spinToSpecialOrthogonal (realCliffordForm (k + k) 0) (f g) =
      realCliffordSpecialOrthogonalBlockSum k k (g, g)) :
    f = realCliffordSpinDiagonalLiftContinuousMonoidHom k :=
  ContinuousMonoidHom.ext <| congrFun <|
    eq_realCliffordSpinDiagonalLift_of_continuous_lift k f.continuous hlift (map_one f)

end

end TauCeti
