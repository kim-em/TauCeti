/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Curved.Module.Right.Shift
public import TauCeti.Algebra.Homology.DG.Algebra.KoszulTwist
public import TauCeti.Algebra.Homology.DG.Module.Right.Category
public import TauCeti.Algebra.Module.GradedModule.KoszulTwist.Algebra
import TauCeti.Algebra.Ring.Int.Units
import scripts.DocRoles

set_option doc.verso true

/-!
# Shifts of DG right modules, with the suspension on either side

A DG right module $`M` over a DG algebra $`A` can be shifted by an integer $`n` in two ways,
according to the side on which the suspension is written.

* *The shift* $`M[n] = R[n] \otimes M` ({forward}`TauCeti.DGRightModuleCat.shift`), with the
  suspension on the left: $`M[n]^p = M^{p+n}`, differential $`(-1)^n \, dM` and unchanged right
  action. This is the cohomological shift of {name}`TauCeti.CurvedDGRightModuleCat.shift` at
  curvature zero, the convention $`X[1]^p = X^{p+1}` with differential $`-d` of Mathlib's cochain
  complexes.
* *The right shift* $`M \otimes R[n]` ({forward}`TauCeti.DGRightModuleCat.rightShift`), with the
  suspension on the right, between $`M` and the acting algebra: again
  $`(M \otimes R[n])^p = M^{p+n}`, but with the unsigned differential $`dM`, while a homogeneous
  $`a \in A^e` now has to pass the suspension and acts by $`(-1)^{n e} a`, that is, through the
  Koszul automorphism {name}`TauCeti.InternalGrading.koszulTwistAlgEquiv` of $`A`.

The two signs cannot both be dropped: with the unsigned differential and the untwisted action, the
Leibniz rule fails for odd $`n`, while keeping either one gives a DG module. The two shifts are
isomorphic, but not through the identity. The Koszul rule for exchanging the two suspensions gives
the isomorphism $`M \otimes R[n] \cong M[n]`
({forward}`TauCeti.DGRightModuleCat.rightShiftIsoShift`), which multiplies an element of degree $`p`
of $`M` by $`(-1)^{n p}`. It commutes with the differentials and the actions exactly because of this
sign. Without it, the identity of $`M` is a morphism $`M \otimes R[n] \longrightarrow M[n]` exactly
when $`(-1)^n \, dM = dM` and every element of $`A` acts on $`M` as its Koszul twist does
({forward}`TauCeti.DGRightModuleCat.exists_hom_shiftEquiv_eq_rightShiftEquiv_iff`); for odd $`n`
this says that $`2 \, dM = 0` and that the elements of odd degree act by maps killed by $`2`
({forward}`TauCeti.DGRightModuleCat.exists_hom_shiftEquiv_eq_rightShiftEquiv_iff_of_odd`).

The right shift is the shape of a tensor product $`\mathcal{F} \otimes L[n]` of a DG local system
with a rank-one local system placed in a nonzero degree, as in the graded twist of the Viterbo
isomorphism of Barraud–Damian–Humilière–Oancea, and the isomorphism compares it with the shift of
$`\mathcal{F} \otimes L`.

## Main definitions

* {forward}`TauCeti.DGRightModuleCat.shift`, {forward}`TauCeti.DGRightModuleCat.shiftFunctor`: the
  shift $`M[n]`.
* {forward}`TauCeti.DGRightModuleCat.rightShift`,
  {forward}`TauCeti.DGRightModuleCat.rightShiftFunctor`: the right shift $`M \otimes R[n]`.
* {forward}`TauCeti.DGRightModuleCat.rightShiftIsoShift`: the Koszul isomorphism
  $`M \otimes R[n] \cong M[n]`, and
  {forward}`TauCeti.DGRightModuleCat.rightShiftFunctorIsoShiftFunctor`, its naturality.

## Main results

* {forward}`TauCeti.DGRightModuleCat.shiftEquiv_rightShiftIsoShift_hom_apply_of_mem`: on an element
  of degree $`p` of $`M`, the isomorphism is multiplication by $`(-1)^{n p}`.
* {forward}`TauCeti.DGRightModuleCat.exists_hom_shiftEquiv_eq_rightShiftEquiv_iff`,
  {forward}`TauCeti.DGRightModuleCat.exists_hom_shiftEquiv_eq_rightShiftEquiv_iff_of_odd`: the
  identity of $`M` is a morphism $`M \otimes R[n] \longrightarrow M[n]` only when the Koszul signs
  act trivially on $`M`, for odd $`n` only up to two-torsion.

## References

* B. Keller, _Deriving DG categories_, Ann. Sci. École Norm. Sup. (4) 27 (1994), Section 2.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §§1.5 and 4.1.
-/

public section

open CategoryTheory MulOpposite

namespace TauCeti.DGRightModuleCat

universe uR uA uM

variable {R : Type uR} {A : Type uA} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {h : IsDGAlgebra 𝒜 d}

/-! ### The shift $`M[n]` -/

/-- *The shift* $`M[n]` of a DG right module: $`M[n]^p = M^{p+n}`, with differential $`(-1)^n \, dM`
and unchanged right action. -/
-- The carrier must reduce to `M` to state the element-level grading and differential formulas.
@[expose, implicit_reducible]
noncomputable def shift (M : DGRightModuleCat.{uR, uA, uM} h) (n : ℤ) :
    DGRightModuleCat.{uR, uA, uM} h := by
  let S := (CurvedDGRightModuleCat.of M.isDGRightModule.isCurvedDGRightModule_zero).shift n
  let G := (InternalGrading.ofDecomposition M.grading).shift n
  letI : SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece G.piece :=
    S.gradedSMul
  -- Reuse the curved right-module shift at zero curvature.
  have hR : IsDGRightModule h G.piece (negOnePowCast R n • M.differential) :=
    isCurvedDGRightModule_zero_iff.mp S.isCurvedDGRightModule
  exact
    { carrier := M
      grading := G.piece
      differential := negOnePowCast R n • M.differential
      isDGRightModule := hR }

/-- The degree-{lean}`p` piece of $`M[n]` is the degree-$`(p + n)` piece of {lean}`M`. -/
@[simp]
theorem shift_grading (M : DGRightModuleCat.{uR, uA, uM} h) (n p : ℤ) :
    (M.shift n).grading p = M.grading (p + n) := by
  simp only [shift, InternalGrading.shift_piece, InternalGrading.ofDecomposition_piece]

/-- The differential of $`M[n]` is $`(-1)^n \, dM`. -/
theorem shift_differential_apply (M : DGRightModuleCat.{uR, uA, uM} h) (n : ℤ) (x : M) :
    (M.shift n).differential x = n.negOnePow • M.differential x := by
  dsimp only [shift]
  rw [LinearMap.smul_apply, ← negOnePow_smul_eq_negOnePowCast_smul]

/-- The underlying right module of $`M[n]` is that of {lean}`M`: the shift keeps the right action.
-/
noncomputable def shiftEquiv (M : DGRightModuleCat.{uR, uA, uM} h) (n : ℤ) :
    M.shift n ≃ₗ[Aᵐᵒᵖ] M :=
  LinearEquiv.refl Aᵐᵒᵖ M

/-- The identification of $`M[n]` with {lean}`M` is the identity on elements. -/
theorem shiftEquiv_apply (M : DGRightModuleCat.{uR, uA, uM} h) (n : ℤ) (x : M.shift n) :
    M.shiftEquiv n x = (x : M) :=
  (rfl)

/-- The inverse identification of $`M[n]` with {lean}`M` is the identity on elements. -/
@[simp]
theorem shiftEquiv_symm_apply (M : DGRightModuleCat.{uR, uA, uM} h) (n : ℤ) (x : M) :
    (M.shiftEquiv n).symm x = (x : M.shift n) :=
  (rfl)

/-- An element of $`M[n]` has degree {lean}`p` exactly when it has degree $`p + n` in {lean}`M`. -/
@[simp]
theorem shiftEquiv_mem_grading_iff (M : DGRightModuleCat.{uR, uA, uM} h) (n p : ℤ)
    (x : M.shift n) : M.shiftEquiv n x ∈ M.grading (p + n) ↔ x ∈ (M.shift n).grading p := by
  rw [shift_grading]
  rfl

/-- Read in {lean}`M`, the differential of $`M[n]` is $`(-1)^n \, dM`. -/
@[simp]
theorem shiftEquiv_differential (M : DGRightModuleCat.{uR, uA, uM} h) (n : ℤ) (x : M.shift n) :
    M.shiftEquiv n ((M.shift n).differential x) =
      n.negOnePow • M.differential (M.shiftEquiv n x) :=
  M.shift_differential_apply n x

/-- Read in {lean}`M`, the Koszul twist of parameter {lean}`q` of $`M[n]` is $`(-1)^{q n}` times
that of {lean}`M`: an element of degree $`p` of {lean}`M` has degree $`p - n` in $`M[n]`. -/
theorem shiftEquiv_koszulTwist (M : DGRightModuleCat.{uR, uA, uM} h) (n q : ℤ) (x : M.shift n) :
    M.shiftEquiv n ((InternalGrading.ofDecomposition (M.shift n).grading).koszulTwist q x) =
      (q * n).negOnePow •
        (InternalGrading.ofDecomposition M.grading).koszulTwist q (M.shiftEquiv n x) := by
  -- Both sides are linear in `x`; on an element of degree `p` of `M`, of degree `p - n` in `M[n]`,
  -- the two twists are the signs `(-1)^(q (p - n))` and `(-1)^(q p)`.
  have key : (InternalGrading.ofDecomposition (M.shift n).grading).koszulTwist q =
      (((q * n).negOnePow : ℤ) : R) •
        (InternalGrading.ofDecomposition M.grading).koszulTwist q := by
    rw [show InternalGrading.ofDecomposition (M.shift n).grading =
        (InternalGrading.ofDecomposition M.grading).shift n from
      InternalGrading.ext fun p ↦ by
        rw [InternalGrading.ofDecomposition_piece, shift_grading, InternalGrading.shift_piece,
          InternalGrading.ofDecomposition_piece]]
    exact (InternalGrading.ofDecomposition M.grading).koszulTwist_shift n q
  rw [shiftEquiv_apply, shiftEquiv_apply, key, LinearMap.smul_apply, ← negOnePowCast_eq_intCast,
    ← negOnePow_smul_eq_negOnePowCast_smul]

/-- *The shift functor* $`M \mapsto M[n]`, acting on morphisms by the same underlying maps. -/
-- Reducing the object projection keeps its carrier usable in elementwise functor formulas.
@[expose, implicit_reducible]
noncomputable def shiftFunctor (n : ℤ) :
    DGRightModuleCat.{uR, uA, uM} h ⥤ DGRightModuleCat.{uR, uA, uM} h where
  obj M := M.shift n
  map {M N} f :=
    { toLinearMap := f.toLinearMap
      map_mem' := fun {p x} hx ↦ by
        rw [shift_grading] at hx ⊢
        exact f.map_mem' hx
      map_d' := fun x ↦ by
        simp only [shift_differential_apply, map_zsmul_unit, DGRightModuleHom.coe_toLinearMap]
        rw [map_d] }
  map_id M := hom_ext fun x ↦ by
    -- The category identity is opaque; expose the stored underlying map to evaluate it.
    change (𝟙 M) (x : M) = (𝟙 (M.shift n)) x
    simp only [id_apply]
  map_comp f g := hom_ext fun x ↦ by
    rw [comp_apply]
    -- The category composition is opaque; expose the stored underlying map to evaluate it.
    change (f ≫ g) x = g (f x)
    exact comp_apply f g x

/-- The shift functor sends a module to its shift. -/
@[simp]
theorem shiftFunctor_obj (n : ℤ) (M : DGRightModuleCat.{uR, uA, uM} h) :
    (shiftFunctor n).obj M = M.shift n :=
  (rfl)

/-- Shifting a morphism keeps its underlying map. -/
@[simp]
theorem shiftEquiv_shiftFunctor_map (n : ℤ) {M N : DGRightModuleCat.{uR, uA, uM} h} (f : M ⟶ N)
    (x : M.shift n) : N.shiftEquiv n ((shiftFunctor n).map f x) = f (M.shiftEquiv n x) :=
  (rfl)

/-! ### The right shift $`M \otimes R[n]` -/

/-- The Leibniz rule of the action through the Koszul automorphism, for an element of degree
$`q + n` and the unsigned differential: the signs $`(-1)^{q + n}` of {lean}`M` and $`(-1)^n` of the
automorphism combine to $`(-1)^q`. -/
private theorem differential_op_koszulTwistAlgEquiv_smul (M : DGRightModuleCat.{uR, uA, uM} h)
    (n : ℤ) {q : ℤ} {x : M} (hx : x ∈ M.grading (q + n)) (a : A) :
    M.differential (op (InternalGrading.koszulTwistAlgEquiv 𝒜 n a) • x) =
      op (InternalGrading.koszulTwistAlgEquiv 𝒜 n a) • M.differential x +
        q.negOnePow • (op (InternalGrading.koszulTwistAlgEquiv 𝒜 n (d a)) • x) := by
  rw [M.isDGRightModule.leibniz hx, InternalGrading.koszulTwistAlgEquiv_apply 𝒜 n (d a),
    h.toIsNonUnitalDGAlgebra.koszulTwist_map, ← InternalGrading.koszulTwistAlgEquiv_apply,
    op_smul, smul_assoc, smul_smul, ← Int.negOnePow_add]

/-- *The right shift* $`M \otimes R[n]` of a DG right module: $`(M \otimes R[n])^p = M^{p+n}`, with
the unsigned differential $`dM`, on which a homogeneous $`a \in A^e` acts by $`(-1)^{n e} a`,
through the Koszul automorphism of {lean}`A`. -/
-- The carrier must reduce to `M` to state the element-level action and differential formulas.
@[expose, implicit_reducible]
noncomputable def rightShift (M : DGRightModuleCat.{uR, uA, uM} h) (n : ℤ) :
    DGRightModuleCat.{uR, uA, uM} h := by
  let G := (InternalGrading.ofDecomposition M.grading).shift n
  let σ := InternalGrading.koszulTwistAlgEquiv 𝒜 n
  -- Collect the facts about the original action before the twisted one is installed on the same
  -- carrier, so that instance inference cannot confuse the two.
  have hhom : LinearMap.IsHomogeneous M.differential G.piece G.piece 1 :=
    LinearMap.isHomogeneous_def.mpr fun q x hx ↦ by
      simp only [G, InternalGrading.shift_piece, InternalGrading.ofDecomposition_piece] at hx ⊢
      simpa only [add_right_comm] using M.isDGRightModule.isHomogeneous.map_mem hx
  have hsq := M.isDGRightModule.sq_zero
  have hmem {p q : ℤ} {a : A} (ha : a ∈ 𝒜 p) {x : M} (hx : x ∈ M.grading q) :
      op (σ a) • x ∈ M.grading (p + q) := by
    rw [add_comm, InternalGrading.koszulTwistAlgEquiv_apply]
    exact op_smul_mem_of_mem_graded (InternalGrading.koszulTwist_mem_ofDecomposition 𝒜 ha n) hx
  have htower (r : R) (a : A) (x : M) : op (σ (r • a)) • x = r • (op (σ a) • x) := by
    simp only [map_smul, op_smul, smul_assoc]
  -- The Koszul automorphism read on the opposite algebra, spelled out so that its values reduce.
  let σop : Aᵐᵒᵖ →+* Aᵐᵒᵖ :=
    { toFun := fun a ↦ op (σ a.unop)
      map_one' := by simp
      map_mul' := fun a b ↦ by simp
      map_zero' := by simp
      map_add' := fun a b ↦ by simp }
  letI : Module Aᵐᵒᵖ M := Module.compHom M σop
  letI : IsScalarTower R Aᵐᵒᵖ M := ⟨fun r a x ↦ htower r a.unop x⟩
  letI : SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece G.piece :=
    ⟨fun {p q} a x ha hx ↦ by
      simp only [G, InternalGrading.shift_piece, InternalGrading.ofDecomposition_piece] at hx ⊢
      rw [InternalGrading.mem_opposite_piece_iff, InternalGrading.ofDecomposition_piece] at ha
      have hax := hmem ha hx
      rw [← add_assoc] at hax
      -- The twisted action of `a` is the original action of its Koszul twist.
      exact hax⟩
  exact
    { carrier := M
      grading := G.piece
      differential := M.differential
      isDGRightModule :=
        { isHomogeneous := hhom
          sq_zero := hsq
          leibniz := fun {q x} hx a ↦ by
            simp only [G, InternalGrading.shift_piece, InternalGrading.ofDecomposition_piece] at hx
            exact differential_op_koszulTwistAlgEquiv_smul M n hx a } }

/-- The degree-{lean}`p` piece of $`M \otimes R[n]` is the degree-$`(p + n)` piece of {lean}`M`. -/
@[simp]
theorem rightShift_grading (M : DGRightModuleCat.{uR, uA, uM} h) (n p : ℤ) :
    (M.rightShift n).grading p = M.grading (p + n) := by
  simp only [rightShift, InternalGrading.shift_piece, InternalGrading.ofDecomposition_piece]

/-- The underlying module of $`M \otimes R[n]` over the ground ring is that of {lean}`M`. This
identification is not right {lean}`A`-linear: the action on $`M \otimes R[n]` is twisted. -/
noncomputable def rightShiftEquiv (M : DGRightModuleCat.{uR, uA, uM} h) (n : ℤ) :
    M.rightShift n ≃ₗ[R] M :=
  LinearEquiv.refl R M

/-- The identification of $`M \otimes R[n]` with {lean}`M` is the identity on elements. -/
theorem rightShiftEquiv_apply (M : DGRightModuleCat.{uR, uA, uM} h) (n : ℤ)
    (x : M.rightShift n) : M.rightShiftEquiv n x = (x : M) :=
  (rfl)

/-- The inverse identification of $`M \otimes R[n]` with {lean}`M` is the identity on elements. -/
@[simp]
theorem rightShiftEquiv_symm_apply (M : DGRightModuleCat.{uR, uA, uM} h) (n : ℤ) (x : M) :
    (M.rightShiftEquiv n).symm x = (x : M.rightShift n) :=
  (rfl)

/-- An element of $`M \otimes R[n]` has degree {lean}`p` exactly when it has degree $`p + n` in
{lean}`M`. -/
@[simp]
theorem rightShiftEquiv_mem_grading_iff (M : DGRightModuleCat.{uR, uA, uM} h) (n p : ℤ)
    (x : M.rightShift n) :
    M.rightShiftEquiv n x ∈ M.grading (p + n) ↔ x ∈ (M.rightShift n).grading p := by
  rw [rightShift_grading]
  rfl

/-- Read in {lean}`M`, the differential of $`M \otimes R[n]` is the differential of {lean}`M`, with
no sign. -/
@[simp]
theorem rightShiftEquiv_differential (M : DGRightModuleCat.{uR, uA, uM} h) (n : ℤ)
    (x : M.rightShift n) :
    M.rightShiftEquiv n ((M.rightShift n).differential x) =
      M.differential (M.rightShiftEquiv n x) :=
  (rfl)

/-- Read in {lean}`M`, the right action on $`M \otimes R[n]` is the action of {lean}`M` through the
Koszul automorphism of parameter {lean}`n`. -/
@[simp]
theorem rightShiftEquiv_smul (M : DGRightModuleCat.{uR, uA, uM} h) (n : ℤ) (a : Aᵐᵒᵖ)
    (x : M.rightShift n) :
    M.rightShiftEquiv n (a • x) =
      op (InternalGrading.koszulTwistAlgEquiv 𝒜 n a.unop) • M.rightShiftEquiv n x :=
  (rfl)

/-- *The action on $`M \otimes R[n]`*: a homogeneous $`a \in A^e` passes the suspension and acts by
$`(-1)^{n e} a`. -/
theorem rightShiftEquiv_op_smul_of_mem (M : DGRightModuleCat.{uR, uA, uM} h) (n : ℤ) {e : ℤ}
    {a : A} (ha : a ∈ 𝒜 e) (x : M.rightShift n) :
    M.rightShiftEquiv n (op a • x) = (n * e).negOnePow • (op a • M.rightShiftEquiv n x) := by
  rw [rightShiftEquiv_smul, unop_op, InternalGrading.koszulTwistAlgEquiv_apply_of_mem 𝒜 n ha,
    op_smul, smul_assoc]

/-- *The right shift functor* $`M \mapsto M \otimes R[n]`, acting on morphisms by the same
underlying maps. -/
-- Reducing the object projection keeps its carrier usable in elementwise functor formulas.
@[expose, implicit_reducible]
noncomputable def rightShiftFunctor (n : ℤ) :
    DGRightModuleCat.{uR, uA, uM} h ⥤ DGRightModuleCat.{uR, uA, uM} h where
  obj M := M.rightShift n
  map {M N} f :=
    { toLinearMap :=
        { toFun := fun x ↦ (f (x : M) : N)
          map_add' := fun x y ↦ map_add f (x : M) y
          -- The twisted actions on both sides are the original actions of the twisted scalar.
          map_smul' := fun a x ↦
            f.map_smul' (op (InternalGrading.koszulTwistAlgEquiv 𝒜 n a.unop)) (x : M) }
      map_mem' := fun {p x} hx ↦ by
        rw [rightShift_grading] at hx ⊢
        exact f.map_mem' hx
      map_d' := fun x ↦ map_d f (x : M) }
  map_id M := hom_ext fun x ↦ by
    -- The category identity is opaque; expose the stored underlying map to evaluate it.
    change (𝟙 M) (x : M) = (𝟙 (M.rightShift n)) x
    simp only [id_apply]
  map_comp f g := hom_ext fun x ↦ by
    rw [comp_apply]
    -- The category composition is opaque; expose the stored underlying map to evaluate it.
    change (f ≫ g) x = g (f x)
    exact comp_apply f g x

/-- The right shift functor sends a module to its right shift. -/
@[simp]
theorem rightShiftFunctor_obj (n : ℤ) (M : DGRightModuleCat.{uR, uA, uM} h) :
    (rightShiftFunctor n).obj M = M.rightShift n :=
  (rfl)

/-- Right-shifting a morphism keeps its underlying map. -/
@[simp]
theorem rightShiftEquiv_rightShiftFunctor_map (n : ℤ) {M N : DGRightModuleCat.{uR, uA, uM} h}
    (f : M ⟶ N) (x : M.rightShift n) :
    N.rightShiftEquiv n ((rightShiftFunctor n).map f x) = f (M.rightShiftEquiv n x) :=
  (rfl)

/-! ### Exchanging the two suspensions -/

/-- The Koszul sign $`(-1)^{n p}` on the elements of degree $`p` of {lean}`M`, as a right-linear
equivalence from $`M \otimes R[n]` to $`M[n]`. -/
private noncomputable def rightShiftLinearEquivShift (M : DGRightModuleCat.{uR, uA, uM} h)
    (n : ℤ) : M.rightShift n ≃ₗ[Aᵐᵒᵖ] M.shift n where
  toFun x := (M.shiftEquiv n).symm
    ((InternalGrading.ofDecomposition M.grading).koszulTwist n (M.rightShiftEquiv n x))
  invFun y := (M.rightShiftEquiv n).symm
    ((InternalGrading.ofDecomposition M.grading).koszulTwist n (M.shiftEquiv n y))
  map_add' x y := by simp only [map_add]
  map_smul' a x := by
    rw [rightShiftEquiv_smul, InternalGrading.koszulTwist_op_koszulTwistAlgEquiv_smul, op_unop,
      map_smul,
      RingHom.id_apply]
  left_inv x := (InternalGrading.ofDecomposition M.grading).koszulTwist_koszulTwist n (x : M)
  right_inv y := (InternalGrading.ofDecomposition M.grading).koszulTwist_koszulTwist n (y : M)

/-- Read in {lean}`M`, the Koszul equivalence is the Koszul twist of {lean}`M`. -/
private theorem shiftEquiv_rightShiftLinearEquivShift (M : DGRightModuleCat.{uR, uA, uM} h)
    (n : ℤ) (x : M.rightShift n) :
    M.shiftEquiv n (M.rightShiftLinearEquivShift n x) =
      (InternalGrading.ofDecomposition M.grading).koszulTwist n (M.rightShiftEquiv n x) :=
  LinearEquiv.apply_symm_apply _ _

/-- Read in {lean}`M`, the inverse Koszul equivalence is the Koszul twist of {lean}`M`. -/
private theorem rightShiftEquiv_rightShiftLinearEquivShift_symm
    (M : DGRightModuleCat.{uR, uA, uM} h) (n : ℤ) (x : M.shift n) :
    M.rightShiftEquiv n ((M.rightShiftLinearEquivShift n).symm x) =
      (InternalGrading.ofDecomposition M.grading).koszulTwist n (M.shiftEquiv n x) :=
  LinearEquiv.apply_symm_apply _ _

/-- *Exchanging the suspensions*: the isomorphism $`M \otimes R[n] \cong M[n]` which multiplies an
element of degree $`p` of {lean}`M` by the Koszul sign $`(-1)^{n p}`. -/
noncomputable def rightShiftIsoShift (M : DGRightModuleCat.{uR, uA, uM} h) (n : ℤ) :
    M.rightShift n ≅ M.shift n :=
  isoMk (M.rightShiftLinearEquivShift n)
    (fun q x ↦ by
      rw [← rightShiftEquiv_mem_grading_iff, ← shiftEquiv_mem_grading_iff,
        shiftEquiv_rightShiftLinearEquivShift]
      refine ⟨fun hx ↦ InternalGrading.koszulTwist_mem_ofDecomposition _ hx n, fun hx ↦ ?_⟩
      simpa only [InternalGrading.koszulTwist_koszulTwist] using
        InternalGrading.koszulTwist_mem_ofDecomposition _ hx n)
    (fun x ↦ (M.shiftEquiv n).injective <| by
      rw [shiftEquiv_differential, shiftEquiv_rightShiftLinearEquivShift,
        shiftEquiv_rightShiftLinearEquivShift, rightShiftEquiv_differential,
        M.isDGRightModule.koszulTwist_map])

/-- Read in {lean}`M`, the isomorphism $`M \otimes R[n] \cong M[n]` is the Koszul twist of
{lean}`M`. -/
@[simp]
theorem shiftEquiv_rightShiftIsoShift_hom_apply (M : DGRightModuleCat.{uR, uA, uM} h) (n : ℤ)
    (x : M.rightShift n) :
    M.shiftEquiv n ((M.rightShiftIsoShift n).hom x) =
      (InternalGrading.ofDecomposition M.grading).koszulTwist n (M.rightShiftEquiv n x) := by
  rw [rightShiftIsoShift, isoMk_hom_apply]
  exact M.shiftEquiv_rightShiftLinearEquivShift n x

/-- Read in {lean}`M`, the inverse isomorphism $`M[n] \cong M \otimes R[n]` is the Koszul twist of
{lean}`M`. -/
@[simp]
theorem rightShiftEquiv_rightShiftIsoShift_inv_apply (M : DGRightModuleCat.{uR, uA, uM} h)
    (n : ℤ) (x : M.shift n) :
    M.rightShiftEquiv n ((M.rightShiftIsoShift n).inv x) =
      (InternalGrading.ofDecomposition M.grading).koszulTwist n (M.shiftEquiv n x) := by
  rw [rightShiftIsoShift, isoMk_inv_apply]
  exact M.rightShiftEquiv_rightShiftLinearEquivShift_symm n x

/-- On an element of degree {lean}`p` of {lean}`M`, the isomorphism $`M \otimes R[n] \cong M[n]` is
multiplication by $`(-1)^{n p}`. -/
theorem shiftEquiv_rightShiftIsoShift_hom_apply_of_mem (M : DGRightModuleCat.{uR, uA, uM} h)
    (n : ℤ) {p : ℤ} {x : M.rightShift n} (hx : M.rightShiftEquiv n x ∈ M.grading p) :
    M.shiftEquiv n ((M.rightShiftIsoShift n).hom x) =
      (n * p).negOnePow • M.rightShiftEquiv n x := by
  rw [shiftEquiv_rightShiftIsoShift_hom_apply, InternalGrading.koszulTwist_apply_of_mem _
      (by rwa [InternalGrading.ofDecomposition_piece]),
    ← negOnePowCast_eq_intCast, ← negOnePow_smul_eq_negOnePowCast_smul]

/-- On an element of degree {lean}`p` of {lean}`M`, the inverse isomorphism
$`M[n] \cong M \otimes R[n]` is again multiplication by $`(-1)^{n p}`. -/
theorem rightShiftEquiv_rightShiftIsoShift_inv_apply_of_mem (M : DGRightModuleCat.{uR, uA, uM} h)
    (n : ℤ) {p : ℤ} {x : M.shift n} (hx : M.shiftEquiv n x ∈ M.grading p) :
    M.rightShiftEquiv n ((M.rightShiftIsoShift n).inv x) =
      (n * p).negOnePow • M.shiftEquiv n x := by
  rw [rightShiftEquiv_rightShiftIsoShift_inv_apply, InternalGrading.koszulTwist_apply_of_mem _
      (by rwa [InternalGrading.ofDecomposition_piece]),
    ← negOnePowCast_eq_intCast, ← negOnePow_smul_eq_negOnePowCast_smul]

/-- The isomorphisms $`M \otimes R[n] \cong M[n]` are natural in $`M`. -/
noncomputable def rightShiftFunctorIsoShiftFunctor (n : ℤ) :
    rightShiftFunctor.{uR, uA, uM} (h := h) n ≅ shiftFunctor n :=
  NatIso.ofComponents (fun M ↦ M.rightShiftIsoShift n) fun {M N} f ↦ hom_ext fun x ↦ by
    refine (N.shiftEquiv n).injective ?_
    rw [comp_apply, comp_apply, shiftEquiv_rightShiftIsoShift_hom_apply,
      rightShiftEquiv_rightShiftFunctor_map, shiftEquiv_shiftFunctor_map,
      shiftEquiv_rightShiftIsoShift_hom_apply]
    -- A morphism preserves degrees, so it commutes with the Koszul twists.
    exact (DGRightModuleHom.map_koszulTwist f n (M.rightShiftEquiv n x)).symm

/-- The component of {name}`rightShiftFunctorIsoShiftFunctor` at {lean}`M` is
{name}`rightShiftIsoShift`. -/
@[simp]
theorem rightShiftFunctorIsoShiftFunctor_hom_app (n : ℤ) (M : DGRightModuleCat.{uR, uA, uM} h) :
    (rightShiftFunctorIsoShiftFunctor n).hom.app M = (M.rightShiftIsoShift n).hom :=
  (rfl)

/-- The inverse component of {name}`rightShiftFunctorIsoShiftFunctor` at {lean}`M` is the inverse of
{name}`rightShiftIsoShift`. -/
@[simp]
theorem rightShiftFunctorIsoShiftFunctor_inv_app (n : ℤ) (M : DGRightModuleCat.{uR, uA, uM} h) :
    (rightShiftFunctorIsoShiftFunctor n).inv.app M = (M.rightShiftIsoShift n).inv :=
  (rfl)

/-! ### When the identity is a comparison -/

/-- The identity of the underlying module, from $`M \otimes R[n]` to $`M[n]`, as a right-linear
equivalence, when every element acts on {lean}`M` as its Koszul twist does. -/
private noncomputable def rightShiftLinearEquivShiftOfSmul (M : DGRightModuleCat.{uR, uA, uM} h)
    (n : ℤ)
    (hs : ∀ (a : A) (x : M), op (InternalGrading.koszulTwistAlgEquiv 𝒜 n a) • x = op a • x) :
    M.rightShift n ≃ₗ[Aᵐᵒᵖ] M.shift n where
  toFun x := (M.shiftEquiv n).symm (M.rightShiftEquiv n x)
  invFun y := (M.rightShiftEquiv n).symm (M.shiftEquiv n y)
  map_add' x y := by rw [map_add, map_add]
  map_smul' a x := by
    rw [rightShiftEquiv_smul, hs, op_unop, map_smul, RingHom.id_apply]
  left_inv x := by simp only [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]
  right_inv y := by simp only [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]

/-- Read in {lean}`M`, the identity equivalence $`M \otimes R[n] \simeq M[n]` is the identity. -/
private theorem shiftEquiv_rightShiftLinearEquivShiftOfSmul (M : DGRightModuleCat.{uR, uA, uM} h)
    (n : ℤ)
    (hs : ∀ (a : A) (x : M), op (InternalGrading.koszulTwistAlgEquiv 𝒜 n a) • x = op a • x)
    (x : M.rightShift n) :
    M.shiftEquiv n (M.rightShiftLinearEquivShiftOfSmul n hs x) = M.rightShiftEquiv n x :=
  LinearEquiv.apply_symm_apply _ _

/-- *When the Koszul sign of $`M \otimes R[n] \cong M[n]` can be dropped*: the identity of the
underlying module of {lean}`M` is a morphism of DG right modules from $`M \otimes R[n]` to $`M[n]`
exactly when $`(-1)^n \, dM = dM` and every $`a \in A` acts on {lean}`M` as its Koszul twist does, a
homogeneous $`a \in A^e` acting as $`(-1)^{n e} a`. For odd {lean}`n` this asks that $`2 \, dM`
vanish and that the elements of odd degree act by maps killed by $`2`
({forward}`TauCeti.DGRightModuleCat.exists_hom_shiftEquiv_eq_rightShiftEquiv_iff_of_odd`). -/
theorem exists_hom_shiftEquiv_eq_rightShiftEquiv_iff (M : DGRightModuleCat.{uR, uA, uM} h)
    (n : ℤ) :
    (∃ f : M.rightShift n ⟶ M.shift n, ∀ x, M.shiftEquiv n (f x) = M.rightShiftEquiv n x) ↔
      (∀ x : M, n.negOnePow • M.differential x = M.differential x) ∧
        ∀ (a : A) (x : M), op (InternalGrading.koszulTwistAlgEquiv 𝒜 n a) • x = op a • x := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨fun x ↦ ?_, fun a x ↦ ?_⟩
    · have hd := congrArg (M.shiftEquiv n) (map_d f ((M.rightShiftEquiv n).symm x))
      rwa [shiftEquiv_differential, hf, hf, rightShiftEquiv_differential,
        LinearEquiv.apply_symm_apply] at hd
    · have hs := congrArg (M.shiftEquiv n) (map_smul f (op a) ((M.rightShiftEquiv n).symm x))
      rwa [hf, rightShiftEquiv_smul, unop_op, LinearEquiv.apply_symm_apply, map_smul, hf,
        LinearEquiv.apply_symm_apply] at hs
  · rintro ⟨hd, hs⟩
    refine ⟨(isoMk (M.rightShiftLinearEquivShiftOfSmul n hs) (fun q x ↦ ?_) (fun x ↦ ?_)).hom,
      fun x ↦ by rw [isoMk_hom_apply, shiftEquiv_rightShiftLinearEquivShiftOfSmul]⟩
    · rw [← rightShiftEquiv_mem_grading_iff, ← shiftEquiv_mem_grading_iff,
        shiftEquiv_rightShiftLinearEquivShiftOfSmul]
    · refine (M.shiftEquiv n).injective ?_
      rw [shiftEquiv_differential, shiftEquiv_rightShiftLinearEquivShiftOfSmul,
        shiftEquiv_rightShiftLinearEquivShiftOfSmul, rightShiftEquiv_differential, hd]

/-- Every element of {lean}`A` acts on {lean}`M` as its Koszul twist does as soon as the elements of
a set spanning {lean}`A` over {lean}`R` do: both sides are {lean}`R`-linear in the element. -/
theorem op_koszulTwistAlgEquiv_smul_eq_of_span_eq_top (M : DGRightModuleCat.{uR, uA, uM} h)
    (n : ℤ) {s : Set A} (hspan : Submodule.span R s = ⊤)
    (hs : ∀ a ∈ s, ∀ x : M, op (InternalGrading.koszulTwistAlgEquiv 𝒜 n a) • x = op a • x)
    (a : A) (x : M) : op (InternalGrading.koszulTwistAlgEquiv 𝒜 n a) • x = op a • x := by
  have ha : a ∈ Submodule.span R s := hspan ▸ Submodule.mem_top
  induction ha using Submodule.span_induction with
  | mem a ha => exact hs a ha x
  | zero => rw [map_zero, MulOpposite.op_zero, zero_smul]
  | add a b _ _ ha hb => rw [map_add, MulOpposite.op_add, add_smul, ha, hb, MulOpposite.op_add,
      add_smul]
  | smul r a _ ha => rw [map_smul, op_smul, smul_assoc, ha, op_smul, smul_assoc]

/-- The sign $`-1` of {lean}`a` acts on {lean}`M` as {lean}`a` does exactly when the action of
{lean}`a` is killed by $`2`. -/
private theorem op_neg_one_smul_smul_eq_iff (M : DGRightModuleCat.{uR, uA, uM} h) (a : A)
    (x : M) : op ((-1 : ℤˣ) • a) • x = op a • x ↔ 2 • (op a • x) = 0 := by
  rw [Units.neg_smul, one_smul, MulOpposite.op_neg, neg_smul, ← neg_one_smul_eq_self_iff,
    Units.neg_smul, one_smul]

/-- *For odd {lean}`n` the identity is a comparison only up to two-torsion*: the identity of the
underlying module of {lean}`M` is a morphism of DG right modules from $`M \otimes R[n]` to $`M[n]`
exactly when $`2 \, dM = 0` and every element of odd degree of {lean}`A` acts on {lean}`M` by a map
killed by $`2`. -/
theorem exists_hom_shiftEquiv_eq_rightShiftEquiv_iff_of_odd (M : DGRightModuleCat.{uR, uA, uM} h)
    {n : ℤ} (hn : Odd n) :
    (∃ f : M.rightShift n ⟶ M.shift n, ∀ x, M.shiftEquiv n (f x) = M.rightShiftEquiv n x) ↔
      (∀ x : M, 2 • M.differential x = 0) ∧
        ∀ (e : ℤ), Odd e → ∀ a ∈ 𝒜 e, ∀ x : M, 2 • (op a • x) = 0 := by
  rw [exists_hom_shiftEquiv_eq_rightShiftEquiv_iff, Int.negOnePow_odd n hn]
  refine and_congr (forall_congr' fun x ↦ ?_) ⟨fun hs e he a ha x ↦ ?_,
    fun hs ↦ M.op_koszulTwistAlgEquiv_smul_eq_of_span_eq_top n (s := ⋃ e, (𝒜 e : Set A)) ?_ ?_⟩
  · exact neg_one_smul_eq_self_iff _
  · have hax := hs a x
    rwa [InternalGrading.koszulTwistAlgEquiv_apply_of_mem 𝒜 n ha, Int.negOnePow_odd _ (hn.mul he),
      op_neg_one_smul_smul_eq_iff] at hax
  · -- The homogeneous elements span `A`.
    simp_rw [Submodule.span_iUnion, Submodule.span_eq]
    exact (DirectSum.Decomposition.isInternal 𝒜).submodule_iSup_eq_top
  · -- The Koszul twist multiplies a homogeneous `a ∈ Aᵉ` by `(-1)^(n e)`.
    simp only [Set.mem_iUnion, SetLike.mem_coe]
    rintro a ⟨e, ha⟩ x
    rw [InternalGrading.koszulTwistAlgEquiv_apply_of_mem 𝒜 n ha]
    rcases Int.even_or_odd e with he | he
    · rw [Int.negOnePow_even _ (he.mul_left n), one_smul]
    · rw [Int.negOnePow_odd _ (hn.mul he), op_neg_one_smul_smul_eq_iff]
      exact hs _ he a ha x

end TauCeti.DGRightModuleCat
