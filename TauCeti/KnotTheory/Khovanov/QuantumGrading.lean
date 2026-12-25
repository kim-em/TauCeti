/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.GradedAlgebra.Basic
public import TauCeti.Algebra.Algebra.Frobenius.Coalgebra.Graded
public import TauCeti.Algebra.DualNumber.Grading
public import TauCeti.Algebra.Module.GradedModule.Finsupp
public import TauCeti.Algebra.Module.GradedModule.GradedObject
public import TauCeti.Algebra.Module.GradedModule.Shift
public import TauCeti.Algebra.Module.GradedModule.TensorProduct.Basic
public import TauCeti.Algebra.Module.GradedModule.Trivial
public import TauCeti.KnotTheory.Khovanov.Frobenius
import scripts.DocRoles

set_option doc.verso true

/-!
# The quantum grading of the Khovanov Frobenius algebra

Khovanov homology is bigraded: besides the cochain degree it carries a quantum degree, which on the
rank-two Frobenius algebra $`V = R[\varepsilon]` of {module}`TauCeti.KnotTheory.Khovanov.Frobenius`
(with $`X = \varepsilon`) puts $`1` in degree $`1` and $`X` in degree $`-1`. This file constructs
that grading and records the degrees of the four Frobenius structure maps:

```
m : V ⊗ V → V   and   Δ : V → V ⊗ V   have degree -1,
η : R → V       and   ε : V → R       have degree +1,
```

where $`V \otimes V` carries the total-degree grading and $`R` the grading concentrated in degree
$`0`. These degrees are what make the differential of the Khovanov complex preserve the quantum
grading once each resolution is shifted by its number of $`1`-smoothings.

With the shift convention $`(M\langle k\rangle)_j = M_{j-k}`, the regraded algebra
$`W = V\langle-1\rangle`, which is {forward_lean}`(TauCeti.Khovanov.quantumGrading R).shift 1`,
has its unit and multiplication in degree $`0` and $`X` in degree $`-2`: it is an even-supported
graded Frobenius algebra whose counit has degree $`2` and coproduct has degree $`-2`. In the
opposite degree-two algebra grading {name}`TauCeti.dualNumberIntegerGrade` of $`R` (with
$`\deg 1 = 0` and $`\deg X = 2`), the counit has degree $`-2`, the coproduct has degree $`2`, and
the handle element $`2 \cdot X` lies in degree $`2`.

The homogeneous pieces of $`V` form a Mathlib graded object of $`R`-modules,
{forward}`TauCeti.Khovanov.quantumGradedObject` of $`R`, whose categorical total is identified with
the underlying algebra $`R[\varepsilon]` by {name}`TauCeti.InternalGrading.totalIso`.

## Main definitions

* {forward}`TauCeti.Khovanov.quantumDegree`: the quantum degrees $`1, -1` of the basis vectors
  $`1, \varepsilon`.
* {forward}`TauCeti.Khovanov.quantumGrading`: the quantum grading of $`R[\varepsilon]`, an internal
  grading.
* {forward}`TauCeti.Khovanov.quantumGradedObject`: its homogeneous pieces as a graded object of
  {name}`ModuleCat` $`R`.
* {forward}`TauCeti.Khovanov.instGradedAlgebraShiftOne`: the graded algebra
  $`W = V\langle-1\rangle`.

## Main results

* {forward}`TauCeti.Khovanov.mem_quantumGrading_piece_iff`: $`x` has degree $`p` exactly when its
  scalar coordinate vanishes unless $`p = 1` and its $`\varepsilon`-coordinate vanishes unless
  $`p = -1`.
* {forward}`TauCeti.Khovanov.quantumGrading_piece_eq_bot`: every degree other than $`\pm1` vanishes.
* {forward}`TauCeti.Khovanov.mul_mem_quantumGrading_piece`: multiplication lowers the total degree
  by one.
* {forward}`TauCeti.Khovanov.isHomogeneous_mul'`, {forward}`TauCeti.Khovanov.isHomogeneous_comul`,
  {forward}`TauCeti.Khovanov.isHomogeneous_algebraLinearMap`,
  {forward}`TauCeti.Khovanov.isHomogeneous_counit`: the degrees of the four structure maps.
* {forward}`TauCeti.Khovanov.parityGrading_quantumGrading_shift_one_one`,
  {forward}`TauCeti.Khovanov.isHomogeneous_counit_shift_one`, and
  {forward}`TauCeti.Khovanov.isHomogeneous_comul_shift_one`: even support and degrees $`2`, $`-2` on
  $`W = V\langle-1\rangle`.
* {forward}`TauCeti.Khovanov.isHomogeneous_counit_dualNumberIntegerGrade`,
  {forward}`TauCeti.Khovanov.isHomogeneous_comul_dualNumberIntegerGrade`, and
  {forward}`TauCeti.Khovanov.handleElem_mem_dualNumberIntegerGrade_two`: degrees $`-2`, $`2` for
  $`\deg X = 2`.

## References

* M. Khovanov, _A categorification of the Jones polynomial_, Duke Math. J. 101 (2000), §2.
* D. Bar-Natan, _On Khovanov's categorification of the Jones polynomial_,
  Algebr. Geom. Topol. 2 (2002), §1.
-/

public section

open CategoryTheory TensorProduct DualNumber TrivSqZeroExt

namespace TauCeti.Khovanov

universe u

section CommRing

variable (R : Type u) [CommRing R]

/-- The quantum degrees of the basis $`1, \varepsilon` of $`R[\varepsilon]`
({name}`TauCeti.dualNumberBasis`): $`1` has degree $`1` and $`X = \varepsilon` has degree $`-1`. -/
def quantumDegree : Fin 2 → ℤ := ![1, -1]

/-- The basis vector $`1` has quantum degree $`1`. -/
@[simp]
theorem quantumDegree_zero : quantumDegree 0 = 1 := (rfl)

/-- The basis vector $`\varepsilon` has quantum degree $`-1`. -/
@[simp]
theorem quantumDegree_one : quantumDegree 1 = -1 := (rfl)

/-- The *quantum grading* of the Khovanov Frobenius algebra $`R[\varepsilon]`: the basis vector $`1`
spans degree $`1`, the basis vector $`\varepsilon` spans degree $`-1`, and every other degree is
zero. It is the grading of the free module on the basis $`1, \varepsilon` by
{name}`TauCeti.Khovanov.quantumDegree`, transported to $`R[\varepsilon]`. -/
noncomputable def quantumGrading : InternalGrading R R[ε] ℤ :=
  (InternalGrading.finsupp R quantumDegree).map (dualNumberBasis R).repr.symm

/-- The homogeneous pieces of the quantum grading as a graded object of {lean}`R`-modules: the
quantum-graded object $`V` of Khovanov homology. Its categorical total is identified with
$`R[\varepsilon]` by {lean}`(TauCeti.Khovanov.quantumGrading R).totalIso`. -/
noncomputable abbrev quantumGradedObject : GradedObject ℤ (ModuleCat.{u} R) :=
  (quantumGrading R).toGradedObject

variable {R}

/-- A dual number has quantum degree {lean}`p` exactly when its scalar coordinate vanishes unless
$`p = 1`, and its $`\varepsilon`-coordinate vanishes unless $`p = -1`. -/
theorem mem_quantumGrading_piece_iff {p : ℤ} {x : R[ε]} :
    x ∈ (quantumGrading R).piece p ↔ (x.fst ≠ 0 → p = 1) ∧ (x.snd ≠ 0 → p = -1) := by
  rw [quantumGrading, InternalGrading.mem_map_piece_iff, LinearEquiv.symm_symm,
    InternalGrading.mem_finsupp_piece_iff, Fin.forall_fin_two]
  simp [eq_comm]

/-- Each basis vector of $`R[\varepsilon]` is homogeneous of its quantum degree. -/
theorem dualNumberBasis_mem_quantumGrading_piece (i : Fin 2) :
    dualNumberBasis R i ∈ (quantumGrading R).piece (quantumDegree i) := by
  fin_cases i <;> simp [mem_quantumGrading_piece_iff]

/-- The degree-$`1` piece consists of the scalars. -/
@[simp]
theorem mem_quantumGrading_piece_one_iff {x : R[ε]} :
    x ∈ (quantumGrading R).piece 1 ↔ x.snd = 0 := by
  simp [mem_quantumGrading_piece_iff]

/-- The degree-$`-1` piece consists of the multiples of $`\varepsilon`. -/
@[simp]
theorem mem_quantumGrading_piece_neg_one_iff {x : R[ε]} :
    x ∈ (quantumGrading R).piece (-1) ↔ x.fst = 0 := by
  simp [mem_quantumGrading_piece_iff]

/-- Every quantum degree other than $`1` and $`-1` is zero. -/
theorem quantumGrading_piece_eq_bot {p : ℤ} (h1 : p ≠ 1) (h2 : p ≠ -1) :
    (quantumGrading R).piece p = ⊥ := by
  ext x
  simp [mem_quantumGrading_piece_iff, h1, h2, TrivSqZeroExt.ext_iff]

/-- The quantum-graded object vanishes outside the degrees $`1` and $`-1`. -/
theorem isZero_quantumGradedObject {p : ℤ} (h1 : p ≠ 1) (h2 : p ≠ -1) :
    Limits.IsZero (quantumGradedObject R p) := by
  have : Subsingleton ((quantumGrading R).piece p) := by
    rw [quantumGrading_piece_eq_bot h1 h2]
    infer_instance
  exact ModuleCat.isZero_of_subsingleton _

/-- The unit $`1` has quantum degree $`1`. -/
theorem one_mem_quantumGrading_piece_one : (1 : R[ε]) ∈ (quantumGrading R).piece 1 := by
  simp

/-- The generator $`X = \varepsilon` has quantum degree $`-1`. -/
theorem eps_mem_quantumGrading_piece_neg_one : (ε : R[ε]) ∈ (quantumGrading R).piece (-1) := by
  simp

/-- *Multiplication has quantum degree $`-1`*: the product of elements of degrees {lean}`p` and
{lean}`q` has degree $`p + q - 1`. -/
theorem mul_mem_quantumGrading_piece {p q : ℤ} {x y : R[ε]}
    (hx : x ∈ (quantumGrading R).piece p) (hy : y ∈ (quantumGrading R).piece q) :
    x * y ∈ (quantumGrading R).piece (p + q - 1) := by
  rw [mem_quantumGrading_piece_iff] at hx hy ⊢
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [fst_mul] at h
    rw [hx1 (left_ne_zero_of_mul h), hy1 (right_ne_zero_of_mul h)]
    norm_num
  · rw [DualNumber.snd_mul] at h
    by_cases h' : x.fst * y.snd = 0
    · rw [h', zero_add] at h
      rw [hx2 (left_ne_zero_of_mul h), hy1 (right_ne_zero_of_mul h)]
      norm_num
    · rw [hx1 (left_ne_zero_of_mul h'), hy2 (right_ne_zero_of_mul h')]
      norm_num

/-- *The merge map $`m : V \otimes V \to V` has quantum degree $`-1`*, for the total-degree grading
of $`V \otimes V`. -/
theorem isHomogeneous_mul' :
    LinearMap.IsHomogeneous (LinearMap.mul' R R[ε])
      ((quantumGrading R).tensorProduct (quantumGrading R)).piece (quantumGrading R).piece
      (-1) := by
  rw [LinearMap.isHomogeneous_def]
  intro p x hx
  refine (quantumGrading R).tensorProduct_piece_le (quantumGrading R)
    (C := ((quantumGrading R).piece (p + -1)).comap (LinearMap.mul' R R[ε]))
    (fun q a ha b hb ↦ ?_) hx
  rw [Submodule.mem_comap, LinearMap.mul'_apply]
  convert mul_mem_quantumGrading_piece ha hb using 2
  ring

/-- *The split map $`\Delta : V \to V \otimes V` has quantum degree $`-1`*, for the total-degree
grading of $`V \otimes V`. -/
theorem isHomogeneous_comul :
    LinearMap.IsHomogeneous (Coalgebra.comul (R := R) (A := R[ε]))
      (quantumGrading R).piece ((quantumGrading R).tensorProduct (quantumGrading R)).piece
      (-1) := by
  rw [LinearMap.isHomogeneous_def]
  intro p x hx
  rw [mem_quantumGrading_piece_iff] at hx
  rw [DualNumber.khovanov_comul_apply]
  have hmem {a b : R[ε]} {i j : ℤ} (ha : a ∈ (quantumGrading R).piece i)
      (hb : b ∈ (quantumGrading R).piece j) (hij : i + j = p + -1) :
      a ⊗ₜ[R] b ∈ ((quantumGrading R).tensorProduct (quantumGrading R)).piece (p + -1) :=
    hij ▸ InternalGrading.tmul_mem_tensorProduct _ _ ha hb
  refine add_mem ?_ ?_
  · by_cases h : x.fst = 0
    · simp [h]
    · obtain rfl := hx.1 h
      exact Submodule.smul_mem _ _ (add_mem
        (hmem one_mem_quantumGrading_piece_one eps_mem_quantumGrading_piece_neg_one (by norm_num))
        (hmem eps_mem_quantumGrading_piece_neg_one one_mem_quantumGrading_piece_one (by norm_num)))
  · by_cases h : x.snd = 0
    · simp [h]
    · obtain rfl := hx.2 h
      exact Submodule.smul_mem _ _
        (hmem eps_mem_quantumGrading_piece_neg_one eps_mem_quantumGrading_piece_neg_one rfl)

/-- *The unit $`\eta : R \to V` has quantum degree $`1`*, for the grading of {lean}`R` concentrated
in degree $`0`. -/
theorem isHomogeneous_algebraLinearMap :
    LinearMap.IsHomogeneous (Algebra.linearMap R R[ε]) (trivialGrading R R)
      (quantumGrading R).piece 1 := by
  rw [LinearMap.isHomogeneous_def]
  intro p r hr
  rw [mem_trivialGrading_iff] at hr
  rcases hr with rfl | rfl
  · simp [TrivSqZeroExt.algebraMap_eq_inl]
  · simp

/-- *The counit $`\varepsilon : V \to R` has quantum degree $`1`*, for the grading of {lean}`R`
concentrated in degree $`0`. -/
theorem isHomogeneous_counit :
    LinearMap.IsHomogeneous (Coalgebra.counit (R := R) (A := R[ε]))
      (quantumGrading R).piece (trivialGrading R R) 1 := by
  rw [LinearMap.isHomogeneous_def]
  intro p x hx
  rw [mem_quantumGrading_piece_iff] at hx
  rw [mem_trivialGrading_iff, DualNumber.khovanov_counit_apply]
  by_cases h : x.snd = 0
  · exact Or.inr h
  · exact Or.inl (by rw [hx.2 h]; norm_num)

section Shift

/-! ### The regraded algebra $`W = V\langle-1\rangle` -/

variable (R)

/-- In the regrading $`W = V\langle-1\rangle` of the quantum grading, in which $`1` has degree $`0`,
the unit and multiplication have degree $`0`. -/
instance instGradedMonoidShiftOne : SetLike.GradedMonoid ((quantumGrading R).shift 1).piece where
  one_mem := by simp
  mul_mem i j x y hx hy := by
    simp only [InternalGrading.shift_piece] at hx hy ⊢
    convert mul_mem_quantumGrading_piece hx hy using 2
    ring

/-- The regrading $`W = V\langle-1\rangle` of the quantum grading makes $`R[\varepsilon]` a graded
algebra, with $`1` in degree $`0` and $`X = \varepsilon` in degree $`-2`. Its decomposition is the
one carried by the internal grading. -/
noncomputable instance instGradedAlgebraShiftOne :
    GradedAlgebra ((quantumGrading R).shift 1).piece :=
  { instGradedMonoidShiftOne R,
    (inferInstance : DirectSum.Decomposition ((quantumGrading R).shift 1).piece) with }

/-- The regraded Khovanov algebra $`W = V\langle-1\rangle` is concentrated in even degrees ($`0` and
$`-2`). -/
@[simp] theorem parityGrading_quantumGrading_shift_one_one :
    parityGrading ((quantumGrading R).shift 1).piece 1 = ⊥ :=
  parityGrading_one_eq_bot_iff.mpr fun k => by
    rw [InternalGrading.shift_piece]; exact quantumGrading_piece_eq_bot (by omega) (by omega)

variable {R}

/-- In the regrading $`W = V\langle-1\rangle`, the generator $`X = \varepsilon` has degree $`-2`. -/
theorem eps_mem_quantumGrading_shift_one_piece_neg_two :
    (ε : R[ε]) ∈ ((quantumGrading R).shift 1).piece (-2) := by simp

/-- In the regrading $`W = V\langle-1\rangle` ($`\deg 1 = 0`, $`\deg X = -2`), the counit has degree
$`2`. -/
theorem isHomogeneous_counit_shift_one :
    LinearMap.IsHomogeneous (Coalgebra.counit (R := R) (A := R[ε]))
      ((quantumGrading R).shift 1).piece (trivialGrading R R) 2 :=
  LinearMap.isHomogeneous_def.mpr fun _ _ hx => by
    rw [InternalGrading.shift_piece] at hx
    simpa [add_assoc] using isHomogeneous_counit.map_mem hx

/-- In the regrading $`W = V\langle-1\rangle` ($`\deg 1 = 0`, $`\deg X = -2`), the coproduct has
degree $`-2`. -/
theorem isHomogeneous_comul_shift_one :
    LinearMap.IsHomogeneous (Coalgebra.comul (R := R) (A := R[ε]))
      ((quantumGrading R).shift 1).piece
      (((quantumGrading R).shift 1).tensorProduct ((quantumGrading R).shift 1)).piece (-2) :=
  (Coalgebra.IsFrobenius.isHomogeneous_counit_iff_isHomogeneous_comul_piece
    ((quantumGrading R).shift 1) (-2)).mp (by simpa using isHomogeneous_counit_shift_one)

end Shift

end CommRing

section PositiveDegreeTwo

/-! ### The positive degree-two grading ($`\deg 1 = 0`, $`\deg X = 2`) -/

variable {R : Type u} [CommSemiring R]

/-- With $`\deg 1 = 0` and $`\deg X = 2` ({lean}`TauCeti.dualNumberIntegerGrade R`), the Khovanov
counit has degree $`-2`. -/
theorem isHomogeneous_counit_dualNumberIntegerGrade :
    LinearMap.IsHomogeneous (Coalgebra.counit (R := R) (A := R[ε]))
      (dualNumberIntegerGrade R) (trivialGrading R R) (-2) :=
  LinearMap.isHomogeneous_def.mpr fun p x hx => by
    by_cases hp2 : p = 2
    · subst hp2; simp
    · by_cases hp0 : p = 0
      · subst hp0
        rw [← Nat.cast_zero, dualNumberIntegerGrade_ofNat, mem_dualNumberGrade_zero] at hx
        simp [hx]
      · rw [dualNumberIntegerGrade_eq_bot R hp0 hp2, Submodule.mem_bot] at hx; simp [hx]

attribute [local instance] dualNumberIntegerInternalGradedAlgebra

/-- With $`\deg 1 = 0` and $`\deg X = 2` ({lean}`TauCeti.dualNumberIntegerGrade R`), the Khovanov
coproduct has degree $`2`. -/
theorem isHomogeneous_comul_dualNumberIntegerGrade :
    LinearMap.IsHomogeneous (Coalgebra.comul (R := R) (A := R[ε]))
      (dualNumberIntegerGrade R)
      ((dualNumberIntegerInternalGrading R).tensorProduct
        (dualNumberIntegerInternalGrading R)).piece 2 := by
  rw [← dualNumberIntegerInternalGrading_piece R]
  exact (Coalgebra.IsFrobenius.isHomogeneous_counit_iff_isHomogeneous_comul_piece
    (dualNumberIntegerInternalGrading R) 2).mp
    (by simpa using isHomogeneous_counit_dualNumberIntegerGrade)

/-- With $`\deg 1 = 0` and $`\deg X = 2`, the handle element $`2 \cdot X` has degree $`2`. -/
theorem handleElem_mem_dualNumberIntegerGrade_two :
    Coalgebra.handleElem R R[ε] ∈ dualNumberIntegerGrade R 2 := by
  rw [handleElem_eq]
  exact (dualNumberIntegerGrade R 2).smul_mem 2 (eps_mem_dualNumberIntegerGrade_two R)

end PositiveDegreeTwo

end TauCeti.Khovanov
