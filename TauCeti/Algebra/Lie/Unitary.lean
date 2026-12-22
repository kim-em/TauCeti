/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.Module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.RepresentationTheory.Stabilizer
public import TauCeti.Algebra.Lie.Coadjoint
public import TauCeti.Algebra.Lie.SkewAdjoint.Star
public import TauCeti.Algebra.Star.SelfAdjoint
public import TauCeti.LinearAlgebra.Complex.Module
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.Algebra.Star.SelfAdjoint.BaseChange
import TauCeti.LinearAlgebra.Matrix.Trace.Hermitian
import scripts.DocRoles

set_option doc.verso true

/-!
# The unitary Lie algebra and the coadjoint orbits of $`U(n)`

The Lie algebra of the unitary group $`U(n)` = {name}`Matrix.unitaryGroup` over ι and ℂ is the real
Lie algebra $`\mathfrak{u}(n)` of skew-Hermitian matrices, $`X^\mathsf{H} = -X`
({forward_lean}`TauCeti.unitaryLieAlgebra ι`), the instance for matrices of the Lie subalgebra of
skew-adjoint elements of a star algebra ({name}`TauCeti.skewAdjoint.lieSubalgebra`). It is a real
Lie subalgebra of {forward_lean}`Matrix ι ι ℂ`, not a complex one, and multiplication by $`-i`
identifies it, as a real vector space, with the Hermitian matrices
({forward}`TauCeti.unitaryLieAlgebraEquivSelfAdjoint`, an instance of
{name}`skewAdjoint.negISMulEquiv`). The group acts on it by conjugation,
$`\operatorname{Ad}_U(X) = U X U^\mathsf{H}` ({forward}`TauCeti.unitaryAdjointRepresentation`), and
on its dual by the dual action
$`(\operatorname{Ad}^*_U \nu)(X) = \nu(\operatorname{Ad}_{U^{-1}}(X))`
({forward}`TauCeti.unitaryCoadjointRepresentation`), as for the coadjoint representation of a Lie
group. This is the matrix model of the Lie-group data: in the algebra coordinates of the general
linear group, the Lie algebra of the unitary subgroup is the skew-Hermitian matrices
({name (scope := "TauCeti.Geometry.Lie.Subgroup.Unitary.Basic")}`TauCeti.Lie.unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_iff_conjTranspose_eq_neg`),
and the tangent adjoint action of a unit is conjugation
({name (scope := "TauCeti.Geometry.Lie.Adjoint.Units.Basic")}`TauCeti.Lie.unitsLieAlgebraEquiv_Ad`).

This file identifies the coadjoint representation with conjugation of Hermitian matrices. The
pairing between a Hermitian matrix $`H` and $`X \in \mathfrak{u}(n)`,

$`\langle H, X\rangle = -i tr(H X)`,

is real ({forward}`TauCeti.ofReal_unitaryTracePairing_apply`): with $`X = i K` for a Hermitian $`K`
it is $`\operatorname{tr}(H K)`. It is nondegenerate, since
$`\langle H, i H\rangle = \operatorname{tr}(H^2) = \operatorname{tr}(H^\mathsf{H} H)` vanishes only
for $`H = 0`, so it identifies the Hermitian matrices with $`\mathfrak{u}(n)^*`
({forward}`TauCeti.unitaryTracePairingEquiv`). Through it:

* the coadjoint action is conjugation,
  $`\operatorname{Ad}^*_U \langle H, \cdot\rangle = \langle U H U^\mathsf{H}, \cdot\rangle`
  ({forward}`TauCeti.unitaryCoadjointRepresentation_unitaryTracePairing`), so the coadjoint orbit of
  $`\langle H, \cdot\rangle` is the unitary conjugacy class of $`H`;
* the coadjoint stabilizer of $`\langle H, \cdot\rangle` is the commutant of $`H` in $`U(n)`
  ({forward}`TauCeti.mem_stabilizer_unitaryCoadjointRepresentation_unitaryTracePairing_iff`);
* the infinitesimal coadjoint action is the commutator,
  $`[\xi, \langle H, \cdot\rangle] = \langle \xi H - H \xi, \cdot\rangle`
  ({forward}`TauCeti.lie_unitaryTracePairing`), so the stabilizer of $`\langle H, \cdot\rangle` in
  $`\mathfrak{u}(n)` is the commutant of $`H` in $`\mathfrak{u}(n)`
  ({forward}`TauCeti.mem_lieAnnihilator_unitaryTracePairing_iff`);
* the Kirillov–Kostant–Souriau form of the orbit through $`\langle H, \cdot\rangle` is
  $`\omega([\xi], [\eta]) = -i \operatorname{tr}(H [\xi, \eta])`
  ({forward}`TauCeti.ofReal_kksForm_unitaryTracePairing_mk`).

These are the coordinates in which the diagonal torus of $`U(n)` has the diagonal entries as its
moment map, and in which its moment image is computed by the Schur–Horn theorem, in
{module -checked}`TauCeti.Analysis.Matrix.UnitaryGroup.Kostant`.

## Main definitions

* {forward_lean}`TauCeti.unitaryLieAlgebra ι`: the real Lie algebra $`\mathfrak{u}(n)` of
  skew-Hermitian matrices.
* {forward_lean}`TauCeti.unitaryAdjointRepresentation ι`,
  {forward_lean}`TauCeti.unitaryCoadjointRepresentation ι`: the adjoint and coadjoint
  representations of $`U(n)`.
* {forward_lean}`TauCeti.unitaryTracePairing ι`: the pairing
  $`\langle H, X\rangle = -i tr(H X)` of Hermitian matrices with $`\mathfrak{u}(n)`, and
  {forward_lean}`TauCeti.unitaryTracePairingEquiv ι` the identification of the Hermitian matrices
  with $`\mathfrak{u}(n)^*` that it induces.

## References

* A. A. Kirillov, _Lectures on the Orbit Method_, Graduate Studies in Mathematics 64, AMS, 2004,
  Chapter 1 (coadjoint orbits and the Kirillov–Kostant–Souriau form).
* M. F. Atiyah, _Convexity and commuting Hamiltonians_, Bull. London Math. Soc. *14* (1982),
  1–15, §1.
-/

public section

noncomputable section

open Matrix Module Complex
open scoped ComplexOrder

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

/-! ### The unitary Lie algebra -/

/-- The *unitary Lie algebra* $`\mathfrak{u}(n)`: the real Lie subalgebra of {lean}`Matrix ι ι ℂ`
consisting of the skew-Hermitian matrices, $`X^\mathsf{H} = -X`. It is the Lie algebra of the
unitary group {lean}`Matrix.unitaryGroup ι ℂ`. -/
def unitaryLieAlgebra : LieSubalgebra ℝ (Matrix ι ι ℂ) :=
  skewAdjoint.lieSubalgebra ℝ (Matrix ι ι ℂ)

/-- The unitary Lie algebra $`\mathfrak{u}(n)` is the Lie subalgebra of skew-adjoint elements of the
star algebra {lean}`Matrix ι ι ℂ`. -/
theorem unitaryLieAlgebra_eq_skewAdjoint_lieSubalgebra :
    unitaryLieAlgebra ι = skewAdjoint.lieSubalgebra ℝ (Matrix ι ι ℂ) :=
  (rfl)

variable {ι}

@[simp]
theorem mem_unitaryLieAlgebra_iff {X : Matrix ι ι ℂ} : X ∈ unitaryLieAlgebra ι ↔ Xᴴ = -X :=
  skewAdjoint.mem_lieSubalgebra.trans skewAdjoint.mem_iff

@[simp]
theorem conjTranspose_coe_unitaryLieAlgebra (X : unitaryLieAlgebra ι) :
    (X : Matrix ι ι ℂ)ᴴ = -X :=
  mem_unitaryLieAlgebra_iff.mp X.property

open ComplexConjugate in
/-- The entries of a skew-Hermitian matrix satisfy $`X_{b a} = -\operatorname{conj}(X_{a b})`. -/
theorem coe_unitaryLieAlgebra_apply_swap (X : unitaryLieAlgebra ι) (a b : ι) :
    (X : Matrix ι ι ℂ) b a = -conj ((X : Matrix ι ι ℂ) a b) := by
  have h := congr_fun (congr_fun (conjTranspose_coe_unitaryLieAlgebra X) a) b
  rw [conjTranspose_apply, Matrix.neg_apply] at h
  rw [← map_neg, ← h, star_def, conj_conj]

/-- The diagonal entries of a skew-Hermitian matrix are imaginary. -/
@[simp]
theorem re_coe_unitaryLieAlgebra_apply_self (X : unitaryLieAlgebra ι) (a : ι) :
    ((X : Matrix ι ι ℂ) a a).re = 0 := by
  have h := congrArg re (coe_unitaryLieAlgebra_apply_swap X a a)
  rw [neg_re, conj_re] at h
  linarith

/-- The trace of a skew-Hermitian matrix is imaginary. -/
@[simp]
theorem re_trace_coe_unitaryLieAlgebra (X : unitaryLieAlgebra ι) :
    (X : Matrix ι ι ℂ).trace.re = 0 := by
  have h := congrArg (fun A : Matrix ι ι ℂ ↦ A.trace.re) (conjTranspose_coe_unitaryLieAlgebra X)
  simp only [trace_conjTranspose, star_def, conj_re, trace_neg, neg_re] at h
  linarith

variable (ι) in
/-- *$`\mathfrak{u}(n)` is $`-i` times the Hermitian matrices*: $`X \mapsto -i X` is a real linear
equivalence from the skew-Hermitian onto the Hermitian matrices, with inverse $`K \mapsto i K`. -/
def unitaryLieAlgebraEquivSelfAdjoint :
    unitaryLieAlgebra ι ≃ₗ[ℝ] selfAdjoint.submodule ℝ (Matrix ι ι ℂ) :=
  (LinearEquiv.ofEq _ _ (skewAdjoint.toSubmodule_lieSubalgebra ℝ (Matrix ι ι ℂ))).trans
    skewAdjoint.negISMulEquiv

@[simp]
theorem coe_unitaryLieAlgebraEquivSelfAdjoint_apply (X : unitaryLieAlgebra ι) :
    (unitaryLieAlgebraEquivSelfAdjoint ι X : Matrix ι ι ℂ) = -I • (X : Matrix ι ι ℂ) :=
  skewAdjoint.coe_negISMulEquiv_apply
    ⟨(X : Matrix ι ι ℂ), skewAdjoint.mem_lieSubalgebra.mp X.property⟩

@[simp]
theorem coe_unitaryLieAlgebraEquivSelfAdjoint_symm_apply
    (K : selfAdjoint.submodule ℝ (Matrix ι ι ℂ)) :
    ((unitaryLieAlgebraEquivSelfAdjoint ι).symm K : Matrix ι ι ℂ) = I • (K : Matrix ι ι ℂ) :=
  skewAdjoint.coe_negISMulEquiv_symm_apply (A := Matrix ι ι ℂ) K

instance : FiniteDimensional ℝ (unitaryLieAlgebra ι) :=
  (unitaryLieAlgebraEquivSelfAdjoint ι).symm.finiteDimensional

variable (ι) in
/-- *$`\mathfrak{u}(n)` has real dimension $`n^2`*: it is identified with the Hermitian matrices,
whose real dimension is the complex dimension $`n^2` of all $`n \times n` matrices. -/
theorem finrank_unitaryLieAlgebra :
    finrank ℝ (unitaryLieAlgebra ι) = Fintype.card ι * Fintype.card ι := by
  rw [(unitaryLieAlgebraEquivSelfAdjoint ι).finrank_eq,
    finrank_selfAdjoint_submodule_eq ℝ _ Complex.mem_range_algebraMap_of_isSelfAdjoint
      Complex.val_mk0_I_mem_skewAdjoint,
    finrank_matrix, finrank_self, mul_one]

/-! ### The adjoint and coadjoint representations -/

variable (ι) in
/-- Unitary conjugation on the ambient real matrix Lie algebra. -/
def unitaryConjugation (U : unitaryGroup ι ℂ) :
    Matrix ι ι ℂ →ₗ⁅ℝ⁆ Matrix ι ι ℂ :=
  (Unitary.conjStarAlgAut ℝ (Matrix ι ι ℂ) U).toAlgEquiv.toAlgHom.toLieHom

/-- The ambient unitary conjugation sends {lean}`X` to $`U X U^\mathsf{H}`. -/
@[simp]
theorem unitaryConjugation_apply (U : unitaryGroup ι ℂ) (X : Matrix ι ι ℂ) :
    unitaryConjugation ι U X = U * X * star (U : Matrix ι ι ℂ) := (rfl)

/-- Unitary conjugation preserves the trace of a complex matrix. -/
theorem trace_unitaryConjugation (U : unitaryGroup ι ℂ) (X : Matrix ι ι ℂ) :
    Matrix.trace (unitaryConjugation ι U X) = Matrix.trace X := by
  have hU := Unitary.star_mul_self_of_mem U.property
  rw [unitaryConjugation_apply, Matrix.trace_mul_cycle, hU, Matrix.one_mul]

variable (ι) in
/-- The *adjoint representation* of $`U(n)` on $`\mathfrak{u}(n)`, by conjugation
$`\operatorname{Ad}_U(X) = U X U^\mathsf{H}`.
-/
def unitaryAdjointRepresentation :
    Representation ℝ (unitaryGroup ι ℂ) (unitaryLieAlgebra ι) where
  toFun U :=
    { toFun X := ⟨U * X * star (U : Matrix ι ι ℂ), skewAdjoint.mem_lieSubalgebra.mpr <|
        skewAdjoint.conjugate (skewAdjoint.mem_lieSubalgebra.mp X.property) _⟩
      map_add' X Y := Subtype.ext (by simp [Matrix.mul_add, Matrix.add_mul])
      map_smul' c X := Subtype.ext (by simp) }
  map_one' := LinearMap.ext fun X => Subtype.ext (by simp)
  map_mul' U V := LinearMap.ext fun X => Subtype.ext (by simp [Matrix.mul_assoc])

@[simp]
theorem coe_unitaryAdjointRepresentation_apply (U : unitaryGroup ι ℂ) (X : unitaryLieAlgebra ι) :
    (unitaryAdjointRepresentation ι U X : Matrix ι ι ℂ) = U * X * star (U : Matrix ι ι ℂ) :=
  (rfl)

/-- *The adjoint action is by Lie algebra automorphisms.* -/
theorem unitaryAdjointRepresentation_lie (U : unitaryGroup ι ℂ) (X Y : unitaryLieAlgebra ι) :
    unitaryAdjointRepresentation ι U ⁅X, Y⁆ =
      ⁅unitaryAdjointRepresentation ι U X, unitaryAdjointRepresentation ι U Y⁆ := by
  have hU : star (U : Matrix ι ι ℂ) * U = 1 := Unitary.star_mul_self_of_mem U.property
  ext1
  simp only [coe_unitaryAdjointRepresentation_apply, LieSubalgebra.coe_bracket, Ring.lie_def]
  calc (U : Matrix ι ι ℂ) * (X * Y - Y * X) * star (U : Matrix ι ι ℂ)
      = U * X * (star (U : Matrix ι ι ℂ) * U) * Y * star (U : Matrix ι ι ℂ) -
          U * Y * (star (U : Matrix ι ι ℂ) * U) * X * star (U : Matrix ι ι ℂ) := by
        rw [hU]; noncomm_ring
    _ = _ := by noncomm_ring

variable (ι) in
/-- The *coadjoint representation* of $`U(n)` on $`\mathfrak{u}(n)^*`, the dual of the adjoint
representation: $`(\operatorname{Ad}^*_U \nu)(X) = \nu(\operatorname{Ad}_{U^{-1}}(X))`. -/
def unitaryCoadjointRepresentation :
    Representation ℝ (unitaryGroup ι ℂ) (Dual ℝ (unitaryLieAlgebra ι)) :=
  (unitaryAdjointRepresentation ι).dual

theorem unitaryCoadjointRepresentation_apply_apply (U : unitaryGroup ι ℂ)
    (ν : Dual ℝ (unitaryLieAlgebra ι)) (X : unitaryLieAlgebra ι) :
    unitaryCoadjointRepresentation ι U ν X = ν (unitaryAdjointRepresentation ι U⁻¹ X) :=
  (rfl)

/-! ### The trace pairing -/

variable (ι) in
/-- The *trace pairing* $`\langle H, X\rangle = -i tr(H X)` of a Hermitian matrix $`H` with an
element $`X` of $`\mathfrak{u}(n)`. Its values are real
({forward}`TauCeti.ofReal_unitaryTracePairing_apply`), and it identifies the Hermitian matrices with
$`\mathfrak{u}(n)^*` ({forward}`TauCeti.unitaryTracePairingEquiv`). -/
def unitaryTracePairing :
    selfAdjoint.submodule ℝ (Matrix ι ι ℂ) →ₗ[ℝ] Dual ℝ (unitaryLieAlgebra ι) :=
  LinearMap.mk₂ ℝ (fun H X => (-I * ((H : Matrix ι ι ℂ) * X).trace).re)
    (fun H H' X => by simp [Matrix.add_mul, mul_add])
    (fun c H X => by simp [mul_left_comm (I : ℂ)])
    (fun H X X' => by simp [mul_add])
    (fun c H X => by simp [mul_left_comm (I : ℂ)])

theorem unitaryTracePairing_apply (H : selfAdjoint.submodule ℝ (Matrix ι ι ℂ))
    (X : unitaryLieAlgebra ι) :
    unitaryTracePairing ι H X = (-I * ((H : Matrix ι ι ℂ) * X).trace).re :=
  (rfl)

/-- *The trace pairing is real*: $`-i \operatorname{tr}(H X)` is a real number for Hermitian
{lean}`H` and skew-Hermitian {lean}`X`, namely $`\langle H, X\rangle`. -/
theorem ofReal_unitaryTracePairing_apply (H : selfAdjoint.submodule ℝ (Matrix ι ι ℂ))
    (X : unitaryLieAlgebra ι) :
    (unitaryTracePairing ι H X : ℂ) = -I * ((H : Matrix ι ι ℂ) * X).trace := by
  have h := IsHermitian.re_trace_mul_eq_zero_of_conjTranspose_eq_neg
    (H.property : IsSelfAdjoint (H : Matrix ι ι ℂ)).isHermitian (conjTranspose_coe_unitaryLieAlgebra
        X)
  rw [RCLike.re_to_complex] at h
  apply Complex.ext <;> simp [unitaryTracePairing_apply, h]

/-- The trace pairing is nondegenerate: $`\langle H, i H\rangle = \operatorname{tr}(H^\mathsf{H} H)`
vanishes only for $`H = 0`. -/
theorem unitaryTracePairing_injective : Function.Injective (unitaryTracePairing ι) := by
  refine (injective_iff_map_eq_zero _).mpr fun H hH => ?_
  have hHh : (H : Matrix ι ι ℂ)ᴴ = H := (H.property : IsSelfAdjoint
      (H : Matrix ι ι ℂ)).isHermitian.eq
  have h := ofReal_unitaryTracePairing_apply H ((unitaryLieAlgebraEquivSelfAdjoint ι).symm H)
  rw [hH, LinearMap.zero_apply, ofReal_zero, coe_unitaryLieAlgebraEquivSelfAdjoint_symm_apply] at h
  -- `tr(Hᴴ H) = -i tr(H (i H)) = ⟨H, i H⟩ = 0`.
  refine Subtype.ext (trace_conjTranspose_mul_self_eq_zero_iff.mp (Eq.trans ?_ h.symm))
  simp [hHh, ← mul_assoc]

variable (ι) in
/-- *The trace pairing identifies the Hermitian matrices with $`\mathfrak{u}(n)^*`*:
$`H \mapsto \langle H, \cdot\rangle` is a real linear equivalence. -/
def unitaryTracePairingEquiv :
    selfAdjoint.submodule ℝ (Matrix ι ι ℂ) ≃ₗ[ℝ] Dual ℝ (unitaryLieAlgebra ι) :=
  (unitaryTracePairing ι).linearEquivOfInjective unitaryTracePairing_injective (by
    rw [Subspace.dual_finrank_eq, (unitaryLieAlgebraEquivSelfAdjoint ι).finrank_eq])

@[simp]
theorem unitaryTracePairingEquiv_apply (H : selfAdjoint.submodule ℝ (Matrix ι ι ℂ)) :
    unitaryTracePairingEquiv ι H = unitaryTracePairing ι H :=
  LinearMap.linearEquivOfInjective_apply _ _ _

/-! ### The coadjoint action through the trace pairing -/

/-- *The coadjoint action is conjugation of Hermitian matrices*:
$`\operatorname{Ad}^*_U \langle H, \cdot\rangle = \langle U H U^\mathsf{H}, \cdot\rangle`. -/
@[simp]
theorem unitaryCoadjointRepresentation_unitaryTracePairing (U : unitaryGroup ι ℂ)
    (H : selfAdjoint.submodule ℝ (Matrix ι ι ℂ)) :
    unitaryCoadjointRepresentation ι U (unitaryTracePairing ι H) =
      unitaryTracePairing ι ⟨U * H * star (U : Matrix ι ι ℂ),
        (H.property : IsSelfAdjoint (H : Matrix ι ι ℂ)).conjugate _⟩ := by
  ext X
  apply Complex.ofReal_injective
  simp only [unitaryCoadjointRepresentation_apply_apply, ofReal_unitaryTracePairing_apply,
    coe_unitaryAdjointRepresentation_apply, ← Unitary.star_eq_inv, Unitary.coe_star, star_star]
  -- `tr(H Uᴴ X U) = tr(U H Uᴴ X)` by cyclicity of the trace.
  simp only [← Matrix.mul_assoc]
  rw [trace_mul_comm _ (U : Matrix ι ι ℂ)]
  simp only [Matrix.mul_assoc]

/-- *The coadjoint orbit of $`\langle H, \cdot\rangle` is the unitary conjugacy class of {lean}`H`*,
read through the trace pairing. -/
theorem mem_range_unitaryCoadjointRepresentation_unitaryTracePairing_iff
    {H : selfAdjoint.submodule ℝ (Matrix ι ι ℂ)} {μ : Dual ℝ (unitaryLieAlgebra ι)} :
    μ ∈ Set.range (fun U => unitaryCoadjointRepresentation ι U (unitaryTracePairing ι H)) ↔
      ∃ U : unitaryGroup ι ℂ, ((unitaryTracePairingEquiv ι).symm μ : Matrix ι ι ℂ) =
        U * H * star (U : Matrix ι ι ℂ) := by
  simp only [Set.mem_range, unitaryCoadjointRepresentation_unitaryTracePairing]
  refine exists_congr fun U => ?_
  rw [eq_comm, ← unitaryTracePairingEquiv_apply, ← LinearEquiv.symm_apply_eq, Subtype.ext_iff]

/-- *The coadjoint stabilizer of $`\langle H, \cdot\rangle` is the commutant of {lean}`H`*:
{lean}`U` fixes $`\langle H, \cdot\rangle` exactly when it commutes with {lean}`H`. -/
theorem mem_stabilizer_unitaryCoadjointRepresentation_unitaryTracePairing_iff
    {U : unitaryGroup ι ℂ} {H : selfAdjoint.submodule ℝ (Matrix ι ι ℂ)} :
    U ∈ (unitaryCoadjointRepresentation ι).stabilizer (unitaryTracePairing ι H) ↔
      (U : Matrix ι ι ℂ) * H = H * U := by
  have hU₁ : star (U : Matrix ι ι ℂ) * U = 1 := Unitary.star_mul_self_of_mem U.property
  have hU₂ : (U : Matrix ι ι ℂ) * star (U : Matrix ι ι ℂ) = 1 := Unitary.mul_star_self_of_mem
      U.property
  rw [Representation.mem_stabilizer, unitaryCoadjointRepresentation_unitaryTracePairing,
    unitaryTracePairing_injective.eq_iff, Subtype.ext_iff]
  dsimp only
  refine ⟨fun h => ?_, fun h => by rw [h, Matrix.mul_assoc, hU₂, Matrix.mul_one]⟩
  calc (U : Matrix ι ι ℂ) * H = U * H * (star (U : Matrix ι ι ℂ) * U) := by
        rw [hU₁, Matrix.mul_one]
    _ = U * H * star (U : Matrix ι ι ℂ) * U := by simp only [Matrix.mul_assoc]
    _ = H * U := by rw [h]

/-! ### The infinitesimal coadjoint action and the Kirillov–Kostant–Souriau form -/

/-- *The infinitesimal coadjoint action is the commutator*:
$`[\xi, \langle H, \cdot\rangle] = \langle \xi H - H \xi, \cdot\rangle` for
$`\xi \in \mathfrak{u}(n)`, where $`\xi H - H \xi` is again Hermitian. -/
theorem lie_unitaryTracePairing (ξ : unitaryLieAlgebra ι)
    (H : selfAdjoint.submodule ℝ (Matrix ι ι ℂ)) :
    ⁅ξ, unitaryTracePairing ι H⁆ = unitaryTracePairing ι
      ⟨ξ * H - H * ξ,
        IsSelfAdjoint.mul_sub_mul_of_mem_skewAdjoint H.property (mem_unitaryLieAlgebra_iff.mp
            ξ.property)⟩ := by
  ext X
  apply Complex.ofReal_injective
  rw [Dual.lie_apply, ofReal_neg, ofReal_unitaryTracePairing_apply,
    ofReal_unitaryTracePairing_apply, LieSubalgebra.coe_bracket, Ring.lie_def]
  -- `tr(H X ξ) = tr(ξ H X)` by cyclicity of the trace.
  rw [Matrix.mul_sub, Matrix.sub_mul, trace_sub, trace_sub]
  simp only [Matrix.mul_assoc]
  rw [trace_mul_cycle' (H : Matrix ι ι ℂ) (X : Matrix ι ι ℂ) (ξ : Matrix ι ι ℂ)]
  ring

/-- *The stabilizer of $`\langle H, \cdot\rangle` in $`\mathfrak{u}(n)` is the commutant of
{lean}`H`*: $`[\xi, \langle H, \cdot\rangle] = 0` exactly when {lean}`ξ` commutes with {lean}`H`. -/
theorem mem_lieAnnihilator_unitaryTracePairing_iff {ξ : unitaryLieAlgebra ι}
    {H : selfAdjoint.submodule ℝ (Matrix ι ι ℂ)} :
    ξ ∈ lieAnnihilator ℝ (unitaryLieAlgebra ι) (unitaryTracePairing ι H) ↔
      (ξ : Matrix ι ι ℂ) * H = H * ξ := by
  rw [mem_lieAnnihilator, lie_unitaryTracePairing, ← map_zero (unitaryTracePairing ι),
    unitaryTracePairing_injective.eq_iff, Subtype.ext_iff, Submodule.coe_zero, sub_eq_zero]

/-- *The Kirillov–Kostant–Souriau form in the trace pairing*: on the algebraic tangent model of the
coadjoint orbit through $`\langle H, \cdot\rangle`,
$`\omega([\xi], [\eta]) = -i \operatorname{tr}(H [\xi, \eta])`. -/
theorem ofReal_kksForm_unitaryTracePairing_mk (H : selfAdjoint.submodule ℝ (Matrix ι ι ℂ))
    (ξ η : unitaryLieAlgebra ι) :
    ((unitaryTracePairing ι H).kksForm (Submodule.Quotient.mk ξ) (Submodule.Quotient.mk η) : ℂ) =
      -I * ((H : Matrix ι ι ℂ) * (ξ * η - η * ξ)).trace := by
  rw [Dual.kksForm_mk, ofReal_unitaryTracePairing_apply, LieSubalgebra.coe_bracket, Ring.lie_def]

end TauCeti
