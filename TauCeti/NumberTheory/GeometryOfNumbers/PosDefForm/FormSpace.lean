/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.Algebra.Module.ZLattice.Covolume
public import TauCeti.NumberTheory.GeometryOfNumbers.PosDefForm.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.MulVec.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Euclidean space of a form and its integral lattice

A positive definite form $`A` of rank $`n` turns $`\mathbb{R}^n` into a Euclidean space in which the
integer vectors form a lattice whose Gram matrix in the standard basis is $`A`. This is the metric
model of $`A` used for its geometric invariants: the norm $`\|x\|^2 = x^\top A x`, the lattice
$`\mathbb{Z}^n`, its covolume $`\sqrt{\det A}`, and the comparison of these data across a similarity
class. The inner product is Mathlib's {name}`Matrix.toInnerProductSpace` of the positive definite
matrix $`A`, placed on the type synonym
{forward_lean (ns := TauCeti.PosDefForm.FormSpace)}`FormSpace A` so that different forms give
different metrics on the same coordinates.

## Main definitions

* {forward_lean}`TauCeti.PosDefForm.FormSpace A`: the coordinate space $`\mathbb{R}^n` with
  $`\langle x, y\rangle = x^\top A y`.
* {forward_lean}`TauCeti.PosDefForm.FormSpace.toCoords A`: the coordinates of a point of
  {forward_lean (ns := TauCeti.PosDefForm.FormSpace)}`FormSpace A`.
* {forward_lean}`TauCeti.PosDefForm.intCast v`: the integer vector $`v \in \mathbb{Z}^n` read in
  $`\mathbb{R}^n`.
* {forward_lean}`TauCeti.PosDefForm.stdBasis A`: the standard basis of
  {forward_lean (ns := TauCeti.PosDefForm.FormSpace)}`FormSpace A`, with Gram matrix $`A`.
* {forward_lean}`TauCeti.PosDefForm.stdLattice A`: the lattice $`\mathbb{Z}^n` in
  {forward_lean (ns := TauCeti.PosDefForm.FormSpace)}`FormSpace A`, a {name}`IsZLattice`.
* {forward_lean}`TauCeti.PosDefForm.stdLatticeEquiv A`: the identification of $`\mathbb{Z}^n` with
  {forward_lean (ns := TauCeti.PosDefForm.FormSpace)}`stdLattice A`.
* {forward_lean}`TauCeti.PosDefForm.actGLIsometry A U`: for
  $`U \in \operatorname{GL}_n(\mathbb{Z})`, the linear isometry $`x \mapsto Ux` from
  $`\operatorname{FormSpace}(U^\top A U)` onto
  {forward_lean (ns := TauCeti.PosDefForm.FormSpace)}`FormSpace A`, carrying $`\mathbb{Z}^n` onto
  $`\mathbb{Z}^n`.
* {forward}`TauCeti.PosDefForm.smulPosEquiv` applied to $`A`, $`c` and $`hc`: the identity on
  coordinates from {forward_lean (ns := TauCeti.PosDefForm.FormSpace)}`FormSpace A` to
  $`\operatorname{FormSpace}(c \cdot A)`, a homothety of ratio $`\sqrt{c}` carrying $`\mathbb{Z}^n`
  onto $`\mathbb{Z}^n`.

## Main results

* {forward}`TauCeti.PosDefForm.FormSpace.norm_sq_eq_eval`: $`\|x\|^2 = x^\top A x`.
* {forward}`TauCeti.PosDefForm.gram_stdBasis`: the Gram matrix of the standard basis is $`A`.
* {forward}`TauCeti.PosDefForm.covolume_stdLattice`: the covolume of $`\mathbb{Z}^n` in
  {forward_lean (ns := TauCeti.PosDefForm.FormSpace)}`FormSpace A`, for the volume of its inner
  product, is $`\sqrt{\det A}`; this is {name}`ZLattice.covolume_span_sq_eq_det_gram` applied to the
  standard basis.

## References

* J. Martinet, _Perfect Lattices in Euclidean Spaces_, Grundlehren 327, Springer, 2003, §1.1.
* J. H. Conway, N. J. A. Sloane, _Sphere Packings, Lattices and Groups_, 3rd ed., Springer, 1999,
  Ch. 1 §1.
-/

public section

open Matrix Module Submodule
open scoped InnerProductSpace

namespace TauCeti

namespace PosDefForm

variable {n : ℕ}

/-- The coordinate space $`\mathbb{R}^n` with the inner product $`\langle x, y\rangle = x^\top A y`
of the form $`A`. -/
@[expose] def FormSpace (_A : PosDefForm n) : Type := Fin n → ℝ

namespace FormSpace

variable (A : PosDefForm n)

/-- The norm $`\|x\| = \sqrt{x^\top A x}` of {lean}`FormSpace A`, induced by the positive definite
matrix {lean}`A`. -/
noncomputable instance : NormedAddCommGroup (FormSpace A) := A.val.toNormedAddCommGroup A.prop

/-- The inner product $`\langle x, y\rangle = x^\top A y` of {lean}`FormSpace A`. -/
noncomputable instance : InnerProductSpace ℝ (FormSpace A) :=
  A.val.toInnerProductSpace A.prop.posSemidef

instance : FiniteDimensional ℝ (FormSpace A) := inferInstanceAs (FiniteDimensional ℝ (Fin n → ℝ))

/-- The Borel σ-algebra of {lean}`FormSpace A`; with it, {lean}`FormSpace A` carries the volume of
its inner product. -/
noncomputable instance : MeasurableSpace (FormSpace A) := borel _

instance : BorelSpace (FormSpace A) := ⟨rfl⟩

/-- The coordinates of a point of {lean}`FormSpace A`, a linear equivalence with $`\mathbb{R}^n`. -/
noncomputable def toCoords : FormSpace A ≃ₗ[ℝ] (Fin n → ℝ) := LinearEquiv.refl ℝ (Fin n → ℝ)

/-- The inner product of {lean}`FormSpace A` is the pairing $`x^\top A y` of the coordinates. -/
theorem inner_eq_pairing (x y : FormSpace A) :
    ⟪x, y⟫_ℝ = A.pairing (toCoords A x) (toCoords A y) := by
  rw [pairing_apply, dotProduct_comm]
  -- `Matrix.toInnerProductSpace` defines the inner product as `(A *ᵥ y) ⬝ᵥ star x`, and
  -- `toCoords` is the identity of the type synonym.
  rfl

/-- The squared norm of {lean}`FormSpace A` is the value $`x^\top A x` of the form at the
coordinates. -/
theorem norm_sq_eq_eval (x : FormSpace A) : ‖x‖ ^ 2 = A.eval (toCoords A x) := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_pairing, pairing_self]

end FormSpace

open FormSpace

variable (A : PosDefForm n)

/-- The standard basis of {lean}`FormSpace A`; it is orthonormal only when $`A = 1`. -/
noncomputable def stdBasis : Basis (Fin n) ℝ (FormSpace A) :=
  (Pi.basisFun ℝ (Fin n)).map (toCoords A).symm

@[simp]
theorem toCoords_stdBasis (i : Fin n) : toCoords A (stdBasis A i) = Pi.single i 1 := by
  simp [stdBasis]

@[simp]
theorem stdBasis_repr_apply (x : FormSpace A) (i : Fin n) :
    (stdBasis A).repr x i = toCoords A x i := by
  simp [stdBasis]

@[simp]
theorem inner_stdBasis (i j : Fin n) : ⟪stdBasis A i, stdBasis A j⟫_ℝ = A.val i j := by
  simp [inner_eq_pairing, pairing_apply]

/-- The inner product of {lean}`(x : FormSpace A)` with the {lean}`i`-th standard basis vector is
the {lean}`i`-th coordinate of $`Ax`. -/
theorem inner_stdBasis_right (x : FormSpace A) (i : Fin n) :
    ⟪x, stdBasis A i⟫_ℝ = (A.val *ᵥ toCoords A x) i := by
  rw [inner_eq_pairing, pairing_eq_mulVec_dotProduct, toCoords_stdBasis, dotProduct_single,
    mul_one]

/-- The Gram matrix of the standard basis of {lean}`FormSpace A` is {lean}`A`. -/
@[simp]
theorem gram_stdBasis : Matrix.gram ℝ (stdBasis A) = A.val := by
  ext i j
  simp [Matrix.gram_apply, inner_stdBasis]

/-- {lean}`FormSpace A` has dimension {lean}`n`. -/
@[simp]
theorem finrank_formSpace : finrank ℝ (FormSpace A) = n := by
  rw [finrank_eq_card_basis (stdBasis A), Fintype.card_fin]

/-- The integral lattice $`\mathbb{Z}^n` in {lean}`FormSpace A`: the $`\mathbb{Z}`-span of the
standard basis. -/
noncomputable def stdLattice : Submodule ℤ (FormSpace A) :=
  span ℤ (Set.range (stdBasis A))

/-- {lean}`stdLattice A` is the $`\mathbb{Z}`-span of the standard basis, so Mathlib's
{name}`ZSpan.fundamentalDomain` theory applies. -/
theorem stdLattice_eq_span : stdLattice A = span ℤ (Set.range (stdBasis A)) :=
  (rfl)

/-- The integer vector $`v \in \mathbb{Z}^n` read in $`\mathbb{R}^n`. -/
noncomputable def intCast (v : Fin n → ℤ) : Fin n → ℝ := fun i ↦ (v i : ℝ)

@[simp]
theorem intCast_apply (v : Fin n → ℤ) (i : Fin n) : intCast v i = (v i : ℝ) := by
  rw [intCast]

theorem intCast_injective : Function.Injective (intCast (n := n)) := fun _ _ h ↦
  funext fun i ↦ Int.cast_injective (congrFun h i)

@[simp]
theorem intCast_inj {v w : Fin n → ℤ} : intCast v = intCast w ↔ v = w :=
  intCast_injective.eq_iff

@[simp]
theorem intCast_zero : intCast (0 : Fin n → ℤ) = 0 := by
  ext; simp

@[simp]
theorem intCast_eq_zero_iff {v : Fin n → ℤ} : intCast v = 0 ↔ v = 0 := by
  rw [← intCast_zero, intCast_inj]

@[simp]
theorem intCast_add (v w : Fin n → ℤ) : intCast (v + w) = intCast v + intCast w := by
  ext; simp

@[simp]
theorem intCast_neg (v : Fin n → ℤ) : intCast (-v) = -intCast v := by
  ext; simp

/-- The real vector of a concatenated integer vector is the concatenation of the real vectors. -/
@[simp]
theorem intCast_append {m : ℕ} (u : Fin n → ℤ) (v : Fin m → ℤ) :
    intCast (Fin.append u v) = Fin.append (intCast u) (intCast v) := by
  ext i
  induction i using Fin.addCases <;> simp

@[simp]
theorem intCast_sub (v w : Fin n → ℤ) : intCast (v - w) = intCast v - intCast w := by
  ext; simp

/-- Casting commutes with integer scalar multiplication. Not a {tactic}`simp` lemma: {tactic}`simp`
first rewrites $`d \cdot v` to {lean}`↑d * v`. -/
theorem intCast_zsmul (d : ℤ) (v : Fin n → ℤ) : intCast (d • v) = (d : ℝ) • intCast v := by
  ext; simp

/-- The cast of the integer vector $`c e_i` is the real vector $`c e_i`. -/
@[simp]
theorem intCast_single (i : Fin n) (c : ℤ) :
    intCast (Pi.single i c : Fin n → ℤ) = Pi.single i (c : ℝ) := by
  ext j
  rcases eq_or_ne j i with rfl | h <;> simp [*]

@[simp]
theorem intCast_cons (t : ℤ) (v : Fin n → ℤ) :
    intCast (Fin.cons t v : Fin (n + 1) → ℤ) = Fin.cons (t : ℝ) (intCast v) := by
  ext i
  cases i using Fin.cases <;> simp

/-- Casting the entries of an integer matrix commutes with multiplying an integer vector. -/
@[simp]
theorem map_intCast_mulVec_intCast {m : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) (v : Fin n → ℤ) :
    M.map ((↑) : ℤ → ℝ) *ᵥ intCast v = intCast (M *ᵥ v) := by
  unfold intCast
  exact map_intCast_mulVec M v

/-- A point of {lean}`FormSpace A` lies in {lean}`stdLattice A` exactly when its coordinates are
integers. -/
theorem mem_stdLattice_iff {x : FormSpace A} :
    x ∈ stdLattice A ↔ ∃ v : Fin n → ℤ, toCoords A x = intCast v := by
  rw [stdLattice_eq_span, (stdBasis A).mem_span_iff_repr_mem ℤ]
  simp only [stdBasis_repr_apply, Set.mem_range, algebraMap_int_eq, eq_intCast, funext_iff,
    intCast_apply]
  refine ⟨fun h ↦ ?_, fun ⟨v, hv⟩ i ↦ ⟨v i, (hv i).symm⟩⟩
  choose v hv using h
  exact ⟨v, fun i ↦ (hv i).symm⟩

/-- The point of {lean}`FormSpace A` with integer coordinates {lean}`v` lies in
{lean}`stdLattice A`. -/
@[simp]
theorem toCoords_symm_intCast_mem_stdLattice (v : Fin n → ℤ) :
    (toCoords A).symm (intCast v) ∈ stdLattice A :=
  (mem_stdLattice_iff A).2 ⟨v, (toCoords A).apply_symm_apply _⟩

instance : DiscreteTopology (stdLattice A) :=
  inferInstanceAs (DiscreteTopology (span ℤ (Set.range (stdBasis A))))

instance : IsZLattice ℝ (stdLattice A) :=
  inferInstanceAs (IsZLattice ℝ (span ℤ (Set.range (stdBasis A))))

/-- The covolume of $`\mathbb{Z}^n` in {lean}`FormSpace A` is $`\sqrt{\det A}`. -/
theorem covolume_stdLattice : ZLattice.covolume (stdLattice A) = √A.val.det := by
  rw [← gram_stdBasis A, ← ZLattice.covolume_span_sq_eq_det_gram,
    Real.sqrt_sq (ZLattice.covolume_nonneg _ _), stdLattice_eq_span]

/-- The $`\mathbb{Z}`-basis of {lean}`stdLattice A` given by the standard basis vectors. -/
noncomputable def stdLatticeBasis : Basis (Fin n) ℤ (stdLattice A) :=
  (stdBasis A).restrictScalars ℤ

@[simp]
theorem coe_stdLatticeBasis (i : Fin n) :
    (stdLatticeBasis A i : FormSpace A) = stdBasis A i :=
  (stdBasis A).restrictScalars_apply ℤ i

/-- The integer vectors $`\mathbb{Z}^n` are identified with {lean}`stdLattice A`. -/
noncomputable def stdLatticeEquiv : (Fin n → ℤ) ≃ₗ[ℤ] stdLattice A :=
  (stdLatticeBasis A).equivFun.symm

/-- The integer vector {lean}`v` sits in {lean}`FormSpace A` with coordinates {lean}`v`. -/
@[simp]
theorem toCoords_stdLatticeEquiv (v : Fin n → ℤ) :
    toCoords A (stdLatticeEquiv A v) = intCast v := by
  ext i
  simp [stdLatticeEquiv, Basis.equivFun_symm_apply, Pi.single_apply]

/-- The integer coordinates of a point of {lean}`stdLattice A` are its coordinates in
{lean}`FormSpace A`. -/
@[simp]
theorem intCast_stdLatticeEquiv_symm_apply (x : stdLattice A) (i : Fin n) :
    ((stdLatticeEquiv A).symm x i : ℝ) = toCoords A x i := by
  conv_rhs => rw [← (stdLatticeEquiv A).apply_symm_apply x]
  rw [toCoords_stdLatticeEquiv, intCast_apply]

/-- The squared length of the lattice vector with coordinates $`v \in \mathbb{Z}^n` is
$`v^\top A v`. -/
theorem norm_sq_stdLatticeEquiv (v : Fin n → ℤ) :
    ‖(stdLatticeEquiv A v : FormSpace A)‖ ^ 2 = A.eval (intCast v) := by
  rw [norm_sq_eq_eval, toCoords_stdLatticeEquiv]

/-! ### The action of $`\operatorname{GL}_n(\mathbb{Z})` -/

/-- For $`U \in \operatorname{GL}_n(\mathbb{Z})`, the map $`x \mapsto Ux` is a linear isometry from
$`\operatorname{FormSpace}(U^\top A U)` onto {lean}`FormSpace A`. -/
noncomputable def actGLIsometry (U : GL (Fin n) ℤ) : FormSpace (actGL U A) ≃ₗᵢ[ℝ] FormSpace A :=
  (((toCoords (actGL U A)).trans (Matrix.GeneralLinearGroup.toLin
    (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) U)).toLinearEquiv).trans
      (toCoords A).symm).isometryOfInner fun x y ↦ by
    simp [inner_eq_pairing]

/-- In coordinates, {lean}`actGLIsometry A U` is multiplication by {lean}`U`. -/
@[simp]
theorem toCoords_actGLIsometry (U : GL (Fin n) ℤ) (x : FormSpace (actGL U A)) :
    toCoords A (actGLIsometry A U x) =
      (U : Matrix (Fin n) (Fin n) ℤ).map ((↑) : ℤ → ℝ) *ᵥ toCoords (actGL U A) x := by
  simp [actGLIsometry]

/-- In coordinates, the inverse of {lean}`actGLIsometry A U` is multiplication by $`U^{-1}`. -/
@[simp]
theorem toCoords_actGLIsometry_symm (U : GL (Fin n) ℤ) (y : FormSpace A) :
    toCoords (actGL U A) ((actGLIsometry A U).symm y) =
      (U : Matrix (Fin n) (Fin n) ℤ)⁻¹.map ((↑) : ℤ → ℝ) *ᵥ toCoords A y := by
  conv_rhs => rw [← (actGLIsometry A U).apply_symm_apply y, toCoords_actGLIsometry]
  simpa only [Int.coe_castRingHom] using
    (U.coe_map_inv_mulVec_map_mulVec (Int.castRingHom ℝ) _).symm

/-- $`x \mapsto Ux` carries $`\mathbb{Z}^n \subseteq \operatorname{FormSpace}(U^\top A U)` onto
$`\mathbb{Z}^n` in {forward_lean (ns := TauCeti.PosDefForm.FormSpace)}`FormSpace A`. -/
@[simp]
theorem actGLIsometry_mem_stdLattice_iff (U : GL (Fin n) ℤ) {x : FormSpace (actGL U A)} :
    actGLIsometry A U x ∈ stdLattice A ↔ x ∈ stdLattice (actGL U A) := by
  simp only [mem_stdLattice_iff, toCoords_actGLIsometry]
  refine ⟨fun ⟨w, hw⟩ ↦ ⟨(U : Matrix (Fin n) (Fin n) ℤ)⁻¹ *ᵥ w, ?_⟩, fun ⟨v, hv⟩ ↦
    ⟨(U : Matrix (Fin n) (Fin n) ℤ) *ᵥ v, by rw [hv, map_intCast_mulVec_intCast]⟩⟩
  rw [← map_intCast_mulVec_intCast, ← hw]
  simpa only [Int.coe_castRingHom] using
    (U.coe_map_inv_mulVec_map_mulVec (Int.castRingHom ℝ) (toCoords _ x)).symm

/-- The isometry $`x \mapsto Ux` maps $`\operatorname{stdLattice}(U^\top A U)` onto
{lean}`stdLattice A`. -/
theorem map_stdLattice_actGLIsometry (U : GL (Fin n) ℤ) :
    (stdLattice (actGL U A)).map
        ((actGLIsometry A U).toLinearEquiv.restrictScalars ℤ : FormSpace _ →ₗ[ℤ] FormSpace A) =
      stdLattice A := by
  ext y
  rw [Submodule.mem_map_equiv, ← actGLIsometry_mem_stdLattice_iff A U]
  simp

/-! ### Positive scaling -/

/-- The identity on coordinates, from {lean}`FormSpace A` to $`\operatorname{FormSpace}(c \cdot A)`;
it multiplies lengths by $`\sqrt{c}`. -/
noncomputable def smulPosEquiv (c : ℝ) (hc : 0 < c) :
    FormSpace A ≃ₗ[ℝ] FormSpace (smulPos c hc A) :=
  (toCoords A).trans (toCoords (smulPos c hc A)).symm

/-- {name}`smulPosEquiv` does not change coordinates. -/
@[simp]
theorem toCoords_smulPosEquiv (c : ℝ) (hc : 0 < c) (x : FormSpace A) :
    toCoords (smulPos c hc A) (smulPosEquiv A c hc x) = toCoords A x := by
  simp [smulPosEquiv]

/-- The inverse of {name}`smulPosEquiv` does not change coordinates. -/
@[simp]
theorem toCoords_smulPosEquiv_symm (c : ℝ) (hc : 0 < c) (y : FormSpace (smulPos c hc A)) :
    toCoords A ((smulPosEquiv A c hc).symm y) = toCoords (smulPos c hc A) y := by
  simp [smulPosEquiv]

/-- Scaling a form by $`c > 0` multiplies inner products by {lean}`c`. -/
@[simp]
theorem inner_smulPosEquiv (c : ℝ) (hc : 0 < c) (x y : FormSpace A) :
    ⟪smulPosEquiv A c hc x, smulPosEquiv A c hc y⟫_ℝ = c * ⟪x, y⟫_ℝ := by
  simp [inner_eq_pairing]

/-- Scaling a form by $`c > 0` multiplies lengths by $`\sqrt{c}`. -/
@[simp]
theorem norm_smulPosEquiv (c : ℝ) (hc : 0 < c) (x : FormSpace A) :
    ‖smulPosEquiv A c hc x‖ = √c * ‖x‖ := by
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner x, inner_smulPosEquiv,
    Real.sqrt_mul hc.le]

/-- {name}`smulPosEquiv` carries $`\mathbb{Z}^n` in
{forward_lean (ns := TauCeti.PosDefForm.FormSpace)}`FormSpace A` onto
$`\mathbb{Z}^n \subseteq \operatorname{FormSpace}(c \cdot A)`. -/
@[simp]
theorem smulPosEquiv_mem_stdLattice_iff (c : ℝ) (hc : 0 < c) {x : FormSpace A} :
    smulPosEquiv A c hc x ∈ stdLattice (smulPos c hc A) ↔ x ∈ stdLattice A := by
  simp only [mem_stdLattice_iff, toCoords_smulPosEquiv]

/-- Scaling maps {lean}`stdLattice A` onto $`\operatorname{stdLattice}(c \cdot A)`. -/
theorem map_stdLattice_smulPosEquiv (c : ℝ) (hc : 0 < c) :
    (stdLattice A).map
        ((smulPosEquiv A c hc).restrictScalars ℤ : FormSpace A →ₗ[ℤ] FormSpace _) =
      stdLattice (smulPos c hc A) := by
  ext y
  rw [Submodule.mem_map_equiv, ← smulPosEquiv_mem_stdLattice_iff A c hc]
  simp

end PosDefForm

end TauCeti
