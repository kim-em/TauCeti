/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Spin.Polarization.Hyperbolic
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.HyperbolicPair
public import TauCeti.LinearAlgebra.QuadraticForm.Split
import Mathlib.Tactic.LinearCombination
import scripts.DocRoles

set_option doc.verso true

/-!
# The standard split even-dimensional polarization

For a commutative ring $`K`, the hyperbolic quadratic space on a finite free module $`M` is
$`M^* \times M` with quadratic form $`(f, x) \mapsto f x`. This file gives the coordinate instance
{forward_lean}`M = Fin n → K` its canonical polarization: the two coordinate axes are the isotropic
summands, their polar pairing is evaluation, and the orthogonal remainder is zero. It is the
instance {forward_lean}`M = Fin n → K` of {name}`TauCeti.SpinPolarizationData.hyperbolic`.

Unlike the existence construction for a nondegenerate quadratic form over a separably closed
field, this polarization uses the fixed coordinate summands. Its named coordinate basis can be fed
directly into the spin representation and Kostant-lattice constructions.

## Main declarations

* {forward}`TauCeti.SplitEvenSpace`: the standard hyperbolic quadratic space $`M^* \times M`.
* {forward}`TauCeti.splitEvenForm`: its quadratic form $`(f, x) \mapsto f x`.
* {forward}`TauCeti.splitEvenPolarization`: the canonical polarization by the two coordinate axes.
* {forward}`TauCeti.splitEvenBasis`: the coordinate basis of the first isotropic summand.
* {forward}`TauCeti.splitEvenDualBasis`: the basis of $`M^* \times M` by dual coordinates and
  coordinates, in which the polar form has Gram matrix $`\operatorname{fromBlocks}(0, 1, 1, 0)`.
* {forward}`TauCeti.finrank_splitEvenPolarization_W`: the first isotropic summand has dimension
  $`n`.
* {forward}`TauCeti.isHyperbolicFamily_splitEvenForm`: the coordinate hyperbolic pairs form a family
  of mutually orthogonal hyperbolic pairs.
* {forward}`TauCeti.splitEvenSpaceBaseChange`: the base change
  $`\operatorname{SplitEvenSpace}(R, n) \to \operatorname{SplitEvenSpace}(S, n)` along an algebra
  $`R \to S`, with {forward}`TauCeti.splitEvenForm_splitEvenSpaceBaseChange` showing that it carries
  the split form to its image in $`S`.
* {forward}`TauCeti.splitFormIsometryEquiv`: the isometry from the coordinate split form
  $`q_{2n}(x) = \Sigma_{i < n} x_i x_{2n-1-i}` on $`A^{2n}`
  ({name}`TauCeti.QuadraticForm.splitForm`) to {forward}`TauCeti.splitEvenForm` on $`A` and $`n`,
  sending the standard basis to $`\delta_1^*, \ldots, \delta_n^*, \delta_n, \ldots, \delta_1`.
* {forward}`TauCeti.splitEvenSwap`: the orthogonal automorphism exchanging the vectors
  $`(\delta_j^*, 0)` and $`(0, \delta_j)` of the $`j`-th hyperbolic pair and fixing the others, the
  reflection in their difference; {forward}`TauCeti.splitEvenMixedSwap`: for an idempotent
  $`\varepsilon`, the orthogonal automorphism $`(1 - \varepsilon) + \varepsilon s_j`, the swap over
  $`\varepsilon = 1` and the identity over $`\varepsilon = 0`.

## References

* C. Chevalley, _The Algebraic Theory of Spinors_, Chapter II.
* N. Bourbaki, _Groupes et algèbres de Lie_, Chapters 4--6, Plate IV.
-/

public section

namespace TauCeti

open Module

universe u

/-- The standard split even-dimensional quadratic space on {lean}`Fin n → K`: the product of its
dual coordinate module and coordinate module. -/
abbrev SplitEvenSpace (K : Type u) [CommRing K] (n : ℕ) :=
  Module.Dual K (Fin n → K) × (Fin n → K)

/-- The standard split quadratic form on $`M^* \times M`, given by $`(f, x) \mapsto f x`. -/
def splitEvenForm (K : Type u) [CommRing K] (n : ℕ) :
    QuadraticForm K (SplitEvenSpace K n) :=
  QuadraticForm.dualProd K (Fin n → K)

/-- Evaluation formula for the standard split quadratic form. -/
@[simp]
theorem splitEvenForm_apply (K : Type u) [CommRing K] (n : ℕ)
    (x : SplitEvenSpace K n) : splitEvenForm K n x = x.1 x.2 := by
  simp [splitEvenForm]

/-- The standard split quadratic form is nondegenerate over every commutative ring. -/
theorem nondegenerate_splitEvenForm (K : Type u) [CommRing K] (n : ℕ) :
    (splitEvenForm K n).Nondegenerate := by
  rw [splitEvenForm]
  exact nondegenerate_dualProd (Module.eval_apply_injective K)

/-- Polarization formula for the standard split quadratic form. -/
@[simp]
theorem polar_splitEvenForm (K : Type u) [CommRing K] (n : ℕ)
    (x y : SplitEvenSpace K n) :
    QuadraticMap.polar (splitEvenForm K n) x y = x.1 y.2 + y.1 x.2 := by
  rw [splitEvenForm, polar_dualProd]

/-- The canonical polarization of the standard split quadratic space.

The coordinate axis is the first isotropic summand, the dual-coordinate axis is the second,
and the orthogonal remainder is zero. -/
noncomputable def splitEvenPolarization (K : Type u) [CommRing K] (n : ℕ) :
    SpinPolarizationData (splitEvenForm K n) :=
  SpinPolarizationData.hyperbolic (Module.eval_apply_injective K)

/-- The first isotropic summand of the standard split polarization is {name}`Submodule.snd`. -/
private theorem splitEvenPolarization_W_eq_snd (K : Type u) [CommRing K] (n : ℕ) :
    (splitEvenPolarization K n).W = Submodule.snd K (Module.Dual K (Fin n → K)) (Fin n → K) := by
  rw [splitEvenPolarization, SpinPolarizationData.hyperbolic_W]

/-- The first isotropic summand of the standard split polarization is the coordinate axis. -/
@[simp]
theorem splitEvenPolarization_W (K : Type u) [CommRing K] (n : ℕ) :
    (splitEvenPolarization K n).W =
      (⊥ : Submodule K (Module.Dual K (Fin n → K))).prod ⊤ := by
  rw [splitEvenPolarization_W_eq_snd]
  ext
  simp

/-- The second isotropic summand of the standard split polarization is the dual-coordinate
axis. -/
@[simp]
theorem splitEvenPolarization_W' (K : Type u) [CommRing K] (n : ℕ) :
    (splitEvenPolarization K n).W' =
      (⊤ : Submodule K (Module.Dual K (Fin n → K))).prod ⊥ := by
  rw [splitEvenPolarization, SpinPolarizationData.hyperbolic_W']
  ext
  simp

/-- The standard split even-dimensional polarization has no orthogonal remainder. -/
@[simp]
theorem splitEvenPolarization_line (K : Type u) [CommRing K] (n : ℕ) :
    (splitEvenPolarization K n).line = ⊥ :=
  SpinPolarizationData.hyperbolic_line _

/-- The coordinate basis of the first isotropic summand in the standard split polarization. -/
noncomputable def splitEvenBasis (K : Type u) [CommRing K] (n : ℕ) :
    Module.Basis (Fin n) K (splitEvenPolarization K n).W :=
  (SpinPolarizationData.hyperbolicBasis (Pi.basisFun K (Fin n))).map
    (LinearEquiv.ofEq _ _ (splitEvenPolarization_W_eq_snd K n).symm)

/-- A coordinate-basis vector of the first isotropic summand is the corresponding standard
coordinate vector on the second axis of the split space. -/
@[simp]
theorem coe_splitEvenBasis (K : Type u) [CommRing K] (n : ℕ) (i : Fin n) :
    ((splitEvenBasis K n i : (splitEvenPolarization K n).W) : SplitEvenSpace K n) =
      (0, Pi.single i 1) := by
  rw [splitEvenBasis, Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply,
    SpinPolarizationData.coe_hyperbolicBasis_apply, Pi.basisFun_apply]

/-- The first isotropic summand of the standard split polarization is free, with basis
{name}`TauCeti.splitEvenBasis`. -/
instance (K : Type u) [CommRing K] (n : ℕ) : Module.Free K (splitEvenPolarization K n).W :=
  .of_basis (splitEvenBasis K n)

/-- The first isotropic summand of the standard split polarization is finite. -/
instance (K : Type u) [CommRing K] (n : ℕ) : Module.Finite K (splitEvenPolarization K n).W :=
  .of_basis (splitEvenBasis K n)

/-- The basis of the standard split space $`M^* \times M` given by the dual coordinate functionals
and the coordinate vectors. -/
noncomputable def splitEvenDualBasis (K : Type u) [CommRing K] (n : ℕ) :
    Basis (Fin n ⊕ Fin n) K (SplitEvenSpace K n) :=
  (Pi.basisFun K (Fin n)).dualBasis.prod (Pi.basisFun K (Fin n))

/-- The first half of the split basis consists of the standard dual-coordinate axes. -/
@[simp]
theorem splitEvenDualBasis_inl (K : Type u) [CommRing K] (n : ℕ) (i : Fin n) :
    splitEvenDualBasis K n (Sum.inl i) = ((Pi.basisFun K (Fin n)).coord i, 0) := by
  simp [splitEvenDualBasis, Basis.prod_apply]

/-- The second half of the split basis consists of the standard coordinate axes. -/
@[simp]
theorem splitEvenDualBasis_inr (K : Type u) [CommRing K] (n : ℕ) (i : Fin n) :
    splitEvenDualBasis K n (Sum.inr i) = (0, Pi.single i 1) := by
  simp [splitEvenDualBasis, Basis.prod_apply, Pi.basisFun_apply]

/-- The polar form of the standard split quadratic form pairs each vector of
{name}`TauCeti.splitEvenDualBasis` with its partner, $`\delta_i^*` with $`\delta_i`, and vanishes on
every other pair of basis vectors. -/
-- Priority `high`, so that it fires before the general `TauCeti.polar_splitEvenForm`.
@[simp high]
theorem polar_splitEvenForm_splitEvenDualBasis (K : Type u) [CommRing K] (n : ℕ)
    (x y : Fin n ⊕ Fin n) :
    QuadraticMap.polar (splitEvenForm K n) (splitEvenDualBasis K n x) (splitEvenDualBasis K n y) =
      if y = x.swap then 1 else 0 := by
  rcases x with i | i <;> rcases y with j | j <;> simp [Pi.single_apply, eq_comm]

/-- Two vectors of {name}`TauCeti.splitEvenDualBasis` that are not partners are orthogonal. -/
theorem isOrtho_splitEvenDualBasis (K : Type u) [CommRing K] (n : ℕ) {x y : Fin n ⊕ Fin n}
    (h : y ≠ x.swap) :
    QuadraticMap.IsOrtho (splitEvenForm K n) (splitEvenDualBasis K n x)
      (splitEvenDualBasis K n y) :=
  QuadraticMap.isOrtho_polarBilin.mp (by simp [h])

/-- In the dual-coordinate and coordinate basis, the polar form of the standard split quadratic
form has Gram matrix $`\operatorname{fromBlocks}(0, 1, 1, 0)`. -/
theorem toMatrix_polarBilin_splitEvenForm (K : Type u) [CommRing K] (n : ℕ) :
    LinearMap.BilinForm.toMatrix (splitEvenDualBasis K n) (splitEvenForm K n).polarBilin =
      Matrix.fromBlocks 0 1 1 0 := by
  ext (i | i) (j | j) <;>
    simp [LinearMap.BilinForm.toMatrix_apply, Matrix.one_apply, Pi.single_apply, eq_comm]

section BaseChange

variable (R S : Type*) [CommRing R] [CommRing S] [Algebra R S] (n : ℕ)

/-- The base change $`(f, x) \mapsto (f_S, x_S)` of a vector of the standard split space along an
algebra $`R \to S`: $`f_S` is the functional whose coordinates $`f_S e_i` are the images of
$`f e_i`, and $`x_S` is the coordinatewise image of $`x`. -/
noncomputable def splitEvenSpaceBaseChange : SplitEvenSpace R n →ₗ[R] SplitEvenSpace S n where
  toFun m := (∑ i, algebraMap R S (m.1 (Pi.single i 1)) • LinearMap.proj i,
    fun i ↦ algebraMap R S (m.2 i))
  map_add' m m' := by
    refine Prod.ext (LinearMap.ext fun y ↦ ?_) (funext fun i ↦ ?_)
    · simp only [Prod.fst_add, LinearMap.add_apply, map_add, add_smul, Finset.sum_add_distrib]
    · simp
  map_smul' c m := by
    refine Prod.ext (LinearMap.ext fun y ↦ ?_) (funext fun i ↦ ?_)
    · simp only [Prod.smul_fst, LinearMap.smul_apply, smul_eq_mul, map_mul, mul_smul,
        ← Finset.smul_sum, RingHom.id_apply, algebraMap_smul]
    · simp [Algebra.smul_def]

/-- The functional of a base-changed vector sends {lean}`y` to $`\sum_i f(e_i) \cdot y_i`. -/
theorem splitEvenSpaceBaseChange_fst_apply (m : SplitEvenSpace R n) (y : Fin n → S) :
    (splitEvenSpaceBaseChange R S n m).1 y = ∑ i, m.1 (Pi.single i 1) • y i := by
  simp only [splitEvenSpaceBaseChange, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.coe_sum,
    Finset.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, algebraMap_smul]

/-- The coordinates of the functional of a base-changed vector are the images of the coordinates
of the original functional. -/
@[simp]
theorem splitEvenSpaceBaseChange_fst_single (m : SplitEvenSpace R n) (i : Fin n) :
    (splitEvenSpaceBaseChange R S n m).1 (Pi.single i 1) =
      algebraMap R S (m.1 (Pi.single i 1)) := by
  rw [splitEvenSpaceBaseChange_fst_apply,
    Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp), Pi.single_eq_same,
    Algebra.algebraMap_eq_smul_one]

/-- The vector part of a base-changed vector is the coordinatewise image of the vector part. -/
@[simp]
theorem splitEvenSpaceBaseChange_snd (m : SplitEvenSpace R n) (i : Fin n) :
    (splitEvenSpaceBaseChange R S n m).2 i = algebraMap R S (m.2 i) :=
  (rfl)

/-- The split form of a base-changed vector is the image of the split form of the vector. -/
theorem splitEvenForm_splitEvenSpaceBaseChange (m : SplitEvenSpace R n) :
    splitEvenForm S n (splitEvenSpaceBaseChange R S n m) =
      algebraMap R S (splitEvenForm R n m) := by
  rw [splitEvenForm_apply, splitEvenForm_apply, splitEvenSpaceBaseChange_fst_apply]
  conv_rhs => rw [pi_eq_sum_univ' m.2, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul, map_mul, splitEvenSpaceBaseChange_snd, Algebra.smul_def, mul_comm]

end BaseChange

/-! ### The split form in coordinates -/

section Coordinates

open TauCeti.QuadraticForm (splitForm splitForm_apply)

variable (A : Type*) [CommRing A] (n : ℕ)

/-- The positions of the basis {name}`splitEvenDualBasis` among the coordinates of $`A^{2n}`: the
$`i`-th dual coordinate functional sits at position $`i` and the $`i`-th coordinate vector at
position $`2n - 1 - i`. -/
private def splitIndexEquiv : Fin n ⊕ Fin n ≃ Fin (2 * n) :=
  ((Equiv.refl _).sumCongr Fin.revPerm).trans (finSumFinEquiv.trans (finCongr (two_mul n).symm))

private theorem splitIndexEquiv_inl (i : Fin n) :
    splitIndexEquiv n (.inl i) = Fin.castLE (by omega) i :=
  Fin.ext rfl

private theorem splitIndexEquiv_inr (i : Fin n) :
    splitIndexEquiv n (.inr i) = (Fin.castLE (by omega) i).rev := by
  ext
  simp only [splitIndexEquiv, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr,
    Fin.revPerm_apply, finSumFinEquiv_apply_right, finCongr_apply, Fin.val_cast, Fin.val_natAdd,
    Fin.val_rev, Fin.val_castLE]
  omega

/-- The basis {name}`splitEvenDualBasis` of the split even space, indexed by the coordinates of
$`A^{2n}`. -/
private noncomputable def splitCoordBasis : Module.Basis (Fin (2 * n)) A (SplitEvenSpace A n) :=
  (splitEvenDualBasis A n).reindex (splitIndexEquiv n)

private theorem splitCoordBasis_equivFun_symm_fst (x : Fin (2 * n) → A) (y : Fin n → A) :
    ((splitCoordBasis A n).equivFun.symm x).1 y = ∑ i, x (Fin.castLE (by omega) i) * y i := by
  rw [Module.Basis.equivFun_symm_apply, splitCoordBasis, ← (splitIndexEquiv n).sum_comp,
    Fintype.sum_sum_type]
  simp only [Module.Basis.reindex_apply, Equiv.symm_apply_apply]
  simp [splitIndexEquiv_inl, Prod.fst_sum, LinearMap.sum_apply]

private theorem splitCoordBasis_equivFun_symm_snd (x : Fin (2 * n) → A) (i : Fin n) :
    ((splitCoordBasis A n).equivFun.symm x).2 i = x (Fin.castLE (by omega) i).rev := by
  rw [Module.Basis.equivFun_symm_apply, splitCoordBasis, ← (splitIndexEquiv n).sum_comp,
    Fintype.sum_sum_type]
  simp only [Module.Basis.reindex_apply, Equiv.symm_apply_apply]
  simp [splitIndexEquiv_inr, Prod.snd_sum, Pi.single_apply]

/-- *The standard split form $`q_{2n}` in coordinates.* The linear equivalence from $`A^{2n}` to the
split even space $`M^* \times M`, $`M = A^n`, sending the standard basis to
$`\delta_1^*, \ldots, \delta_n^*, \delta_n, \ldots, \delta_1`, the dual coordinate functionals
followed by the coordinate vectors in reverse order, is an isometry from
$`q_{2n}(x) = \Sigma_{i < n} x_i x_{2n-1-i}` to {lean}`TauCeti.splitEvenForm A n`. -/
noncomputable def splitFormIsometryEquiv :
    (splitForm A (2 * n)).IsometryEquiv (splitEvenForm A n) where
  toLinearEquiv := (splitCoordBasis A n).equivFun.symm
  map_app' x := by
    have h₁ (i : Fin n) : 2 * ((Fin.castLE (by omega) i : Fin (2 * n)) : ℕ) < 2 * n := by
      rw [Fin.val_castLE]
      omega
    have h₂ (i : Fin n) : ¬ 2 * (((Fin.castLE (by omega) i : Fin (2 * n)).rev : Fin (2 * n)) : ℕ) <
        2 * n := by
      rw [Fin.val_rev, Fin.val_castLE]
      omega
    rw [LinearMap.toFun_eq_coe, LinearEquiv.coe_toLinearMap, splitEvenForm_apply,
      splitCoordBasis_equivFun_symm_fst, splitForm_apply, ← (splitIndexEquiv n).sum_comp,
      Fintype.sum_sum_type]
    simp only [splitIndexEquiv_inl, splitIndexEquiv_inr, splitCoordBasis_equivFun_symm_snd, h₁, h₂,
      ↓reduceIte, Finset.sum_const_zero, add_zero]

/-- The dual-coordinate part of the image of {lean}`x`: the functional
$`y \mapsto \Sigma_{i < n} x_i y_i`. -/
@[simp]
theorem splitFormIsometryEquiv_apply_fst (x : Fin (2 * n) → A) (y : Fin n → A) :
    (splitFormIsometryEquiv A n x).1 y = ∑ i, x (Fin.castLE (by omega) i) * y i :=
  splitCoordBasis_equivFun_symm_fst A n x y

/-- The coordinate part of the image of {lean}`x`: its {lean}`i`-th entry is $`x_{2n-1-i}`. -/
@[simp]
theorem splitFormIsometryEquiv_apply_snd (x : Fin (2 * n) → A) (i : Fin n) :
    (splitFormIsometryEquiv A n x).2 i = x (Fin.castLE (by omega) i).rev :=
  splitCoordBasis_equivFun_symm_snd A n x i

/-- The coordinate isometry sends the standard basis vector at position $`i < n` to the dual
coordinate functional $`\delta_i^*`. -/
@[simp]
theorem splitFormIsometryEquiv_single_castLE (i : Fin n) :
    splitFormIsometryEquiv A n (Pi.single (Fin.castLE (by omega) i) 1) =
      (LinearMap.proj i, 0) := by
  refine Prod.ext (LinearMap.ext fun y ↦ ?_) (funext fun j ↦ ?_)
  · simp [Pi.single_apply]
  · simp [Pi.single_apply, Fin.ext_iff]
    omega

/-- The coordinate isometry sends the standard basis vector at position $`2n - 1 - i` to the
coordinate vector $`\delta_i`. -/
@[simp]
theorem splitFormIsometryEquiv_single_rev_castLE (i : Fin n) :
    splitFormIsometryEquiv A n (Pi.single (Fin.castLE (by omega) i).rev 1) =
      (0, Pi.single i 1) := by
  refine Prod.ext (LinearMap.ext fun y ↦ ?_) (funext fun j ↦ ?_)
  · simp only [splitFormIsometryEquiv_apply_fst, LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [Pi.single_apply, ite_eq_right, zero_mul]
    rw [Fin.ext_iff, Fin.val_rev, Fin.val_castLE, Fin.val_castLE]
    omega
  · simp [Pi.single_apply]

/-- The coordinate isometry commutes with base change along an algebra $`A \to B`. -/
theorem splitEvenSpaceBaseChange_splitFormIsometryEquiv (B : Type*) [CommRing B] [Algebra A B]
    (x : Fin (2 * n) → A) :
    splitEvenSpaceBaseChange A B n (splitFormIsometryEquiv A n x) =
      splitFormIsometryEquiv B n (algebraMap A B ∘ x) := by
  refine Prod.ext (LinearMap.ext fun y ↦ ?_) (funext fun i ↦ ?_)
  · rw [splitEvenSpaceBaseChange_fst_apply, splitFormIsometryEquiv_apply_fst]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [splitFormIsometryEquiv_apply_fst, Pi.single_apply, Algebra.smul_def]
  · rw [splitEvenSpaceBaseChange_snd, splitFormIsometryEquiv_apply_snd,
      splitFormIsometryEquiv_apply_snd, Function.comp_apply]

end Coordinates

/-! ### Swapping a hyperbolic pair -/

section Swap

variable {R : Type*} [CommRing R] {n : ℕ}

local notation "q" => splitEvenForm R n

local notation "V" => SplitEvenSpace R n

/-- The difference $`(-\delta_j^*, \delta_j)` of the two vectors of the {lean}`j`-th hyperbolic
pair. -/
private def swapVector (j : Fin n) : V := (-LinearMap.proj j, Pi.single j 1)

private theorem splitEvenForm_swapVector (j : Fin n) : q (swapVector j) = -1 := by
  simp [swapVector]

/-- $`q(-\delta_j^*, \delta_j) = -1` is invertible. -/
private noncomputable local instance (j : Fin n) : Invertible (q (swapVector j)) :=
  ⟨-1, by rw [splitEvenForm_swapVector]; ring, by rw [splitEvenForm_swapVector]; ring⟩

private theorem invOf_splitEvenForm_swapVector (j : Fin n) : ⅟(q (swapVector j)) = -1 :=
  invOf_eq_right_inv (by rw [splitEvenForm_swapVector]; ring)

variable (R) in
/-- *The swap of the {lean}`j`-th hyperbolic pair*: the orthogonal automorphism of the split even
form exchanging $`(\delta_j^*, 0)` and $`(0, \delta_j)` and fixing $`(\delta_i^*, 0)` and
$`(0, \delta_i)` for $`i \ne j` ({forward}`TauCeti.splitEvenSwap_apply`). It is the reflection in
$`(-\delta_j^*, \delta_j)`, a vector with $`q(-\delta_j^*, \delta_j) = -1`. -/
noncomputable def splitEvenSwap (j : Fin n) : QuadraticMap.orthogonalGroup (splitEvenForm R n) :=
  QuadraticMap.reflectionOrthogonal q (swapVector j)

/-- The swap of the {lean}`j`-th hyperbolic pair is
$`v \mapsto v + (v_1(\delta_j) - v_2(j)) (-\delta_j^*, \delta_j)`. -/
theorem splitEvenSwap_apply (j : Fin n) (v : V) :
    (splitEvenSwap R j : V ≃ₗ[R] V) v =
      v + (v.1 (Pi.single j 1) - v.2 j) • ((-LinearMap.proj j, Pi.single j 1) : V) := by
  rw [splitEvenSwap, QuadraticMap.coe_reflectionOrthogonal, QuadraticMap.reflection_apply,
    invOf_splitEvenForm_swapVector, polar_splitEvenForm, sub_eq_add_neg, ← neg_smul]
  congr 2
  simp only [swapVector, LinearMap.neg_apply, LinearMap.proj_apply]
  ring

/-- The swap $`s_j` sends $`(\delta_j^*, 0)` to $`(0, \delta_j)`. -/
@[simp]
theorem splitEvenSwap_apply_proj (j : Fin n) :
    (splitEvenSwap R j : V ≃ₗ[R] V) (LinearMap.proj j, 0) = (0, Pi.single j 1) := by
  rw [splitEvenSwap_apply]
  simp

/-- The swap $`s_j` sends $`(0, \delta_j)` to $`(\delta_j^*, 0)`. -/
@[simp]
theorem splitEvenSwap_apply_single (j : Fin n) :
    (splitEvenSwap R j : V ≃ₗ[R] V) (0, Pi.single j 1) = (LinearMap.proj j, 0) := by
  rw [splitEvenSwap_apply]
  simp

/-- The swap of a hyperbolic pair is an involution. -/
@[simp]
theorem splitEvenSwap_mul_self (j : Fin n) :
    splitEvenSwap R j * splitEvenSwap R j = (1 : QuadraticMap.orthogonalGroup q) :=
  QuadraticMap.reflectionOrthogonal_mul_self _ _

/-- The swap $`s_j` is an involution on vectors. -/
private theorem splitEvenSwap_apply_apply (j : Fin n) (v : V) :
    (splitEvenSwap R j : V ≃ₗ[R] V) ((splitEvenSwap R j : V ≃ₗ[R] V) v) = v := by
  rw [← QuadraticMap.orthogonalGroup.coe_mul_apply, splitEvenSwap_mul_self, Subgroup.coe_one,
    one_apply_eq_self]

/-- The linear map $`v \mapsto (1 - \varepsilon) v + \varepsilon s_j(v)`. -/
private noncomputable def mixedSwapLinearMap (j : Fin n) (ε : R) : V →ₗ[R] V :=
  (1 - ε) • LinearMap.id + ε • ((splitEvenSwap R j : V ≃ₗ[R] V) : V →ₗ[R] V)

private theorem mixedSwapLinearMap_apply (j : Fin n) (ε : R) (v : V) :
    mixedSwapLinearMap j ε v = (1 - ε) • v + ε • (splitEvenSwap R j : V ≃ₗ[R] V) v := by
  simp [mixedSwapLinearMap]

/-- For an idempotent {lean}`ε`, the map $`v \mapsto (1 - \varepsilon) v + \varepsilon s_j(v)` is an
involution. -/
private theorem involutive_mixedSwapLinearMap (j : Fin n) {ε : R} (hε : IsIdempotentElem ε) :
    Function.Involutive (mixedSwapLinearMap j ε) := fun v ↦ by
  simp only [mixedSwapLinearMap_apply, map_add, map_smul, splitEvenSwap_apply_apply, smul_add,
    smul_smul, hε.one_sub.eq, hε.one_sub_mul_self, hε.mul_one_sub_self, hε.eq, zero_smul,
    add_zero, zero_add]
  rw [← add_smul, sub_add_cancel, one_smul]

/-- For an idempotent {lean}`ε`, the map $`v \mapsto (1 - \varepsilon) v + \varepsilon s_j(v)`
preserves the split form. -/
private theorem splitEvenForm_mixedSwapLinearMap (j : Fin n) {ε : R} (hε : IsIdempotentElem ε)
    (v : V) : q (mixedSwapLinearMap j ε v) = q v := by
  have hq : q ((splitEvenSwap R j : V ≃ₗ[R] V) v) = q v :=
    QuadraticMap.mem_orthogonalGroup_iff.mp (splitEvenSwap R j).property v
  simp only [mixedSwapLinearMap_apply, QuadraticMap.map_add, QuadraticMap.map_smul,
    QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, hq, smul_eq_mul]
  linear_combination (2 * q v - QuadraticMap.polar q v ((splitEvenSwap R j : V ≃ₗ[R] V) v)) *
    hε.eq

/-- *The mixture of the identity and a swap along an idempotent.* For an idempotent {lean}`ε` of
{lean}`R`, the orthogonal automorphism $`v \mapsto (1 - \varepsilon) v + \varepsilon s_j(v)`
({forward}`TauCeti.splitEvenMixedSwap_apply`), where $`s_j` is the swap of the {lean}`j`-th
hyperbolic pair ({name}`TauCeti.splitEvenSwap`): it is $`s_j` over $`\varepsilon = 1` and the
identity over $`\varepsilon = 0`. -/
noncomputable def splitEvenMixedSwap (j : Fin n) {ε : R} (hε : IsIdempotentElem ε) :
    QuadraticMap.orthogonalGroup (splitEvenForm R n) :=
  ⟨LinearEquiv.ofInvolutive _ (involutive_mixedSwapLinearMap j hε),
    QuadraticMap.mem_orthogonalGroup_iff.mpr fun v ↦ by
      rw [LinearEquiv.coe_ofInvolutive]
      exact splitEvenForm_mixedSwapLinearMap j hε v⟩

/-- The mixture of the identity and the swap $`s_j` along {lean}`ε` is
$`v \mapsto (1 - \varepsilon) v + \varepsilon s_j(v)`. -/
theorem splitEvenMixedSwap_apply (j : Fin n) {ε : R} (hε : IsIdempotentElem ε) (v : V) :
    (splitEvenMixedSwap j hε : V ≃ₗ[R] V) v =
      (1 - ε) • v + ε • (splitEvenSwap R j : V ≃ₗ[R] V) v := by
  rw [splitEvenMixedSwap, Subgroup.coe_mk, LinearEquiv.coe_ofInvolutive, mixedSwapLinearMap_apply]

/-- The mixture of the identity and the swap $`s_j` along the idempotent $`0` is the identity. -/
@[simp]
theorem splitEvenMixedSwap_zero (j : Fin n) (hε : IsIdempotentElem (0 : R)) :
    splitEvenMixedSwap j hε = 1 :=
  Subtype.ext <| LinearEquiv.ext fun v ↦ by simp [splitEvenMixedSwap_apply]

/-- The mixture of the identity and the swap $`s_j` along the idempotent $`1` is $`s_j`. -/
@[simp]
theorem splitEvenMixedSwap_one (j : Fin n) (hε : IsIdempotentElem (1 : R)) :
    splitEvenMixedSwap j hε = splitEvenSwap R j :=
  Subtype.ext <| LinearEquiv.ext fun v ↦ by simp [splitEvenMixedSwap_apply]

end Swap

variable (K : Type u) [Field K]

/-- The standard split space of {lean}`n` hyperbolic planes has dimension $`2 \cdot n`. -/
theorem finrank_splitEvenSpace (n : ℕ) : finrank K (SplitEvenSpace K n) = 2 * n := by
  simp [SplitEvenSpace, two_mul]

/-- The first isotropic summand in the standard split polarization has dimension {lean}`n`. -/
@[simp]
theorem finrank_splitEvenPolarization_W (n : ℕ) :
    finrank K (splitEvenPolarization K n).W = n := by
  rw [(splitEvenPolarization K n).finrank_W_eq_of_finrank_eq_two_mul
    (finrank_splitEvenSpace K n)]

/-- The first isotropic summand in a nonzero standard split polarization is nonzero. -/
theorem splitEvenPolarization_W_ne_bot {n : ℕ} (hn : n ≠ 0) :
    (splitEvenPolarization K n).W ≠ ⊥ :=
  Submodule.finrank_eq_zero.not.1 <| by
    simpa using hn

/-- The coordinate pairs $`e_i = (0, \delta_i)`, $`f_i = (\delta_i^*, 0)` form a family of mutually
orthogonal hyperbolic pairs for the standard split even form $`(\varphi, x) \mapsto \varphi x`. -/
theorem isHyperbolicFamily_splitEvenForm (K : Type u) [CommRing K] (n : ℕ) :
    QuadraticMap.IsHyperbolicFamily (splitEvenForm K n) (fun i => (0, Pi.single i 1))
      (fun i => (LinearMap.proj i, 0)) where
  left_isotropic _ := by simp
  right_isotropic _ := by simp
  polar_left_right _ := by simp
  polar_left_left _ _ _ := by simp
  polar_left_right_of_ne _ _ hij := by simp [Pi.single_eq_of_ne' hij]
  polar_right_right _ _ _ := by simp

end TauCeti
