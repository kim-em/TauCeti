/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DeligneTorus.MumfordTate.Comodule
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule
public import TauCeti.Algebra.AlgebraicGroup.Representation.VectorStabilizer
public import TauCeti.Algebra.Coalgebra.Comodule.Product
import scripts.DocRoles

set_option doc.verso true

/-!
# The Mumford–Tate group of the mixed-weight Hodge structure $`\mathbb{Q}(0) \oplus \mathbb{Q}(1)`

The direct sum $`\mathbb{Q}(0) \oplus \mathbb{Q}(1)` of the trivial Hodge structure, of weight $`0`,
and the Tate structure, of weight $`-2`, is not pure. In the basis $`(e_0, e_1)` of the two
summands, a real point $`z \in \mathbb{C}^x` of the Deligne torus $`S` acts by
$`\operatorname{diag}(1, |z|^2)`, so its Mumford–Tate group is the torus
$`\{\operatorname{diag}(1, t)\} \cong \mathbb{G}_m` of $`\operatorname{GL}_2`. This file checks the
parts of that description that the scalar clause of the Mumford–Tate API needs:

* the Mumford–Tate group lies in $`\{\operatorname{diag}(1, t)\}`: the functions $`X_{01}`,
  $`X_{10}` and $`X_{00} - 1` on $`\operatorname{GL}_2` lie in its ideal. The off-diagonal entries
  come from the endomorphism $`\operatorname{diag}(1, 0)` of the representation; $`X_{00} - 1` comes
  from the vector $`e_0`, which $`S` fixes, so $`\operatorname{MT}` lies in the stabilizer of
  $`e_0`;
* it is not trivial: $`X_{11} - 1` is not in its ideal, because $`X_{11}` takes the value $`|z|^2`
  on the points of $`S`;
* it contains no scalar matrix other than $`1`: a point of $`\operatorname{MT}` with values in any
  commutative $`\mathbb{Q}`-algebra that is a scalar matrix $`t \cdot 1` has $`t = 1`.

So the scalar clause, that $`\operatorname{MT}(V)` contains the scalars
$`\mathbb{G}_m \subseteq \operatorname{GL}(V)` when $`V \ne 0` is pure of weight $`n \ne 0`, needs
purity: $`\mathbb{Q}(0) \oplus \mathbb{Q}(1)` has a summand of nonzero weight but is not pure, and
its Mumford–Tate group meets the scalars only in $`1`. Compare
$`\operatorname{MT}(\mathbb{Q}(1)) = \mathbb{G}_m`,
{name}`TauCeti.DeligneTorus.mumfordTateHopfIdeal_tateComodule_eq_bot`.

## Main declarations

* {forward}`TauCeti.DeligneTorus.mixedTateComodule`: the representation
  $`\mathbb{R}(0) \times \mathbb{R}(1)` of $`S`.
* {forward}`TauCeti.DeligneTorus.coefficientMatrix_mixedTateComodule`: its coefficient matrix
  $`\operatorname{diag}(1, \operatorname{Nm})`.
* {forward}`TauCeti.DeligneTorus.genericMatrix_mem_mumfordTateHopfIdeal_mixedTateComodule_of_ne`,
  {forward (full := TauCeti.DeligneTorus.genericMatrix_zero_one_mem_mumfordTateHopfIdeal_mixedTateComodule)}`genericMatrix_zero_one_mem_mumfordTateHopfIdeal_mixedTateComodule`,
  {forward (full := TauCeti.DeligneTorus.genericMatrix_one_zero_mem_mumfordTateHopfIdeal_mixedTateComodule)}`genericMatrix_one_zero_mem_mumfordTateHopfIdeal_mixedTateComodule`,
  {forward (full := TauCeti.DeligneTorus.genericMatrix_zero_zero_sub_one_mem_mumfordTateHopfIdeal_mixedTateComodule)}`genericMatrix_zero_zero_sub_one_mem_mumfordTateHopfIdeal_mixedTateComodule`:
  $`\operatorname{MT} \subseteq \{\operatorname{diag}(1, t)\}`.
* {forward (full := TauCeti.DeligneTorus.genericMatrix_one_one_sub_one_notMem_mumfordTateHopfIdeal_mixedTateComodule)}`genericMatrix_one_one_sub_one_notMem_mumfordTateHopfIdeal_mixedTateComodule`,
  {forward (full := TauCeti.DeligneTorus.mumfordTateHopfIdeal_mixedTateComodule_ne_augmentation)}`mumfordTateHopfIdeal_mixedTateComodule_ne_augmentation`:
  $`\operatorname{MT}` is not trivial.
* {forward}`TauCeti.DeligneTorus.eq_one_of_pointToGeneralLinear_eq_scalar_mixedTateComodule`: the
  only scalar point of $`\operatorname{MT}` is $`1`.

## References

* J. S. Milne, _Introduction to Shimura varieties_, §2, p. 31 (the aside after Definition 2.16).
-/

public section

open CategoryTheory _root_.CommHopfAlgCat TauCeti.CommHopfAlgCat TauCeti.GeneralLinear WithConv
open scoped TensorProduct

namespace TauCeti.DeligneTorus

/-- $`O(S)` as a $`\mathbb{Q}`-algebra through $`\mathbb{R}`, the target of the rational coordinate
maps. -/
private noncomputable local instance : Algebra ℚ S := Algebra.compHom S (algebraMap ℚ ℝ)

/-- *The representation $`\mathbb{R}(0) \times \mathbb{R}(1)` of the Deligne torus*, the real form
of the mixed Hodge structure $`\mathbb{Q}(0) \oplus \mathbb{Q}(1)`: the product of the Tate
comodules $`\mathbb{R}(0)` (trivial) and $`\mathbb{R}(1)` (on which a point acts by its norm). -/
noncomputable abbrev mixedTateComodule : Comodule ℝ S (ℝ × ℝ) :=
  @Comodule.Prod ℝ _ S _ _ _ ℝ ℝ _ _ (tateComodule ℝ 0) _ _ (tateComodule ℝ 1)

attribute [local instance] mixedTateComodule

/-- *The coefficient matrix of $`\mathbb{R}(0) \times \mathbb{R}(1)`* in the basis of the two
factors is $`\operatorname{diag}(1, \operatorname{Nm})`. -/
theorem coefficientMatrix_mixedTateComodule :
    Comodule.coefficientMatrix (C := S) (Module.Basis.finTwoProd ℝ) =
      !![1, 0; 0, ((normGroupLike : GroupLike ℝ S) : S)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Comodule.coefficientMatrix_apply, Comodule.matrixCoefficient_def]

local notation "h₀" => comoduleDeligneHom (M := ℝ × ℝ) (Module.Basis.finTwoProd ℝ)

/-- The rational coordinate map of $`\mathbb{R}(0) \times \mathbb{R}(1)` sends the generic matrix to
$`\operatorname{diag}(1, \operatorname{Nm})`. -/
theorem rationalCoordinateMap_genericMatrix_mixedTateComodule (i j : Fin 2) :
    rationalCoordinateMap h₀ (genericMatrix ℚ 2 i j) =
      !![1, 0; 0, ((normGroupLike : GroupLike ℝ S) : S)] i j := by
  rw [rationalCoordinateMap_comoduleDeligneHom_genericMatrix, coefficientMatrix_mixedTateComodule]

/-- *$`\operatorname{MT}(\mathbb{Q}(0) \oplus \mathbb{Q}(1))` lies in the centralizer of
$`\operatorname{diag}(1, 0)`*, because the projection onto the first summand is an endomorphism of
the representation. So the off-diagonal entries lie in the Mumford–Tate ideal
({forward}`genericMatrix_mem_mumfordTateHopfIdeal_mixedTateComodule_of_ne`). -/
theorem centralizerHopfIdeal_le_mumfordTateHopfIdeal_mixedTateComodule :
    centralizerHopfIdeal (coordinateHopfAlgebra ℚ 2)
        ((cotangentDualMatrixEquiv (k := ℚ) (n := 2)).symm !![1, 0; 0, 0]) ≤
      mumfordTateHopfIdeal h₀ := by
  refine centralizerHopfIdeal_le_mumfordTateHopfIdeal_comoduleDeligneHom _
    (LinearMap.inl ℝ ℝ ℝ ∘ₗ LinearMap.fst ℝ ℝ ℝ) ?_ _ ?_
  · apply LinearMap.prod_ext <;> ext <;> simp [TensorProduct.map_tmul, ← Prod.zero_eq_mk]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [LinearMap.toMatrix_apply]

/-- *The off-diagonal entries lie in the Mumford–Tate ideal of
$`\mathbb{Q}(0) \oplus \mathbb{Q}(1)`*: for $`i \ne j`, the $`(i, j)` entry of the commutator of the
generic matrix with $`\operatorname{diag}(1, 0)` is $`\pm X_{ij}`. -/
theorem genericMatrix_mem_mumfordTateHopfIdeal_mixedTateComodule_of_ne {i j : Fin 2}
    (hij : i ≠ j) : genericMatrix ℚ 2 i j ∈ mumfordTateHopfIdeal h₀ := by
  refine centralizerHopfIdeal_le_mumfordTateHopfIdeal_mixedTateComodule ?_
  rw [← HopfIdeal.mem_toIdeal, centralizerHopfIdeal_toIdeal_eq_map_centralizerIdeal,
    LinearEquiv.apply_symm_apply, genericMatrix_apply]
  refine Ideal.mem_map_of_mem _ ?_
  have h := Ideal.mul_mem_left _ (MvPolynomial.C (if i = 0 then -1 else 1 : ℚ))
    (Matrix.commutator_entry_mem_centralizerIdeal (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ) i j)
  fin_cases i <;> fin_cases j <;> simp_all [Matrix.mul_apply]

/-- *$`X_{01}` lies in the Mumford–Tate ideal of $`\mathbb{Q}(0) \oplus \mathbb{Q}(1)`.* -/
theorem genericMatrix_zero_one_mem_mumfordTateHopfIdeal_mixedTateComodule :
    genericMatrix ℚ 2 0 1 ∈ mumfordTateHopfIdeal h₀ :=
  genericMatrix_mem_mumfordTateHopfIdeal_mixedTateComodule_of_ne zero_ne_one

/-- *$`X_{10}` lies in the Mumford–Tate ideal of $`\mathbb{Q}(0) \oplus \mathbb{Q}(1)`.* -/
theorem genericMatrix_one_zero_mem_mumfordTateHopfIdeal_mixedTateComodule :
    genericMatrix ℚ 2 1 0 ∈ mumfordTateHopfIdeal h₀ :=
  genericMatrix_mem_mumfordTateHopfIdeal_mixedTateComodule_of_ne one_ne_zero

/-- *$`\operatorname{MT}(\mathbb{Q}(0) \oplus \mathbb{Q}(1))` fixes the first basis vector*: the
stabilizer of $`e_0` in the standard representation of $`\operatorname{GL}_2` contains the
Mumford–Tate group, because {name}`S` acts trivially on the summand $`\mathbb{Q}(0)`. -/
theorem stabilizerHopfIdeal_le_mumfordTateHopfIdeal_mixedTateComodule :
    letI := standardComodule ℚ 2
    Comodule.stabilizerHopfIdeal ℚ (coordinateHopfAlgebra ℚ 2) (Pi.single 0 1 : Fin 2 → ℚ) ≤
      mumfordTateHopfIdeal h₀ :=
  stabilizerHopfIdeal_le_mumfordTateHopfIdeal_comoduleDeligneHom _ _ <| by
    simp [Module.Basis.equivFun_symm_apply, Fin.sum_univ_two]

/-- *$`X_{00} - 1` lies in the Mumford–Tate ideal of $`\mathbb{Q}(0) \oplus \mathbb{Q}(1)`.* With
{name}`genericMatrix_mem_mumfordTateHopfIdeal_mixedTateComodule_of_ne`, this puts the Mumford–Tate
group inside $`\{\operatorname{diag}(1, t)\}`. -/
theorem genericMatrix_zero_zero_sub_one_mem_mumfordTateHopfIdeal_mixedTateComodule :
    genericMatrix ℚ 2 0 0 - 1 ∈ mumfordTateHopfIdeal h₀ := by
  let := standardComodule ℚ 2
  refine stabilizerHopfIdeal_le_mumfordTateHopfIdeal_mixedTateComodule ?_
  have := Comodule.matrixCoefficient_sub_algebraMap_mem_stabilizerHopfIdeal (k := ℚ)
    (H := coordinateHopfAlgebra ℚ 2) (Pi.basisFun ℚ (Fin 2) 0) ((Pi.basisFun ℚ (Fin 2)).coord 0)
  rw [← Comodule.coefficientMatrix_apply, coefficientMatrix_basisFun] at this
  simpa using this

/-- *$`X_{11} - 1` is not in the Mumford–Tate ideal of $`\mathbb{Q}(0) \oplus \mathbb{Q}(1)`*: it
takes the value $`\operatorname{Nm} - 1 \ne 0` on {name}`S`. -/
theorem genericMatrix_one_one_sub_one_notMem_mumfordTateHopfIdeal_mixedTateComodule :
    genericMatrix ℚ 2 1 1 - 1 ∉ mumfordTateHopfIdeal h₀ := by
  intro hx
  have := mumfordTateHopfIdeal_toIdeal_le_rationalCoordinateKernel h₀ hx
  rw [mem_rationalCoordinateKernel, ← rationalCoordinateMap_apply, map_sub, map_one,
    rationalCoordinateMap_genericMatrix_mixedTateComodule, sub_eq_zero] at this
  exact val_normGroupLike_ne_one (by simpa using this)

/-- *The Mumford–Tate group of $`\mathbb{Q}(0) \oplus \mathbb{Q}(1)` is not trivial.* -/
theorem mumfordTateHopfIdeal_mixedTateComodule_ne_augmentation :
    mumfordTateHopfIdeal h₀ ≠ HopfIdeal.augmentation ℚ (coordinateHopfAlgebra ℚ 2) := by
  intro h
  refine genericMatrix_one_one_sub_one_notMem_mumfordTateHopfIdeal_mixedTateComodule ?_
  simp [h, HopfIdeal.mem_augmentation]

/-- *The Mumford–Tate group of $`\mathbb{Q}(0) \oplus \mathbb{Q}(1)` meets the scalars only in
$`1`.* A point of $`\operatorname{GL}_2` with values in a commutative $`\mathbb{Q}`-algebra
{lean}`A` that lies in the Mumford–Tate group and is a scalar matrix $`t \cdot 1` has $`t = 1`. So
the scalar clause for pure Hodge structures of nonzero weight fails for this mixed one. -/
theorem eq_one_of_pointToGeneralLinear_eq_scalar_mixedTateComodule {A : Type*} [CommRing A]
    [Algebra ℚ A] (g : WithConv (coordinateHopfAlgebra ℚ 2 →ₐ[ℚ] A))
    (hg : (mumfordTateHopfIdeal h₀).toIdeal ≤ RingHom.ker (g.ofConv : _ →+* A)) {t : A}
    (ht : (pointToGeneralLinear 2 g : Matrix (Fin 2) (Fin 2) A) = Matrix.scalar (Fin 2) t) :
    t = 1 := by
  have h0 := hg genericMatrix_zero_zero_sub_one_mem_mumfordTateHopfIdeal_mixedTateComodule
  have h1 := congr_fun₂ ht 0 0
  rw [pointToGeneralLinear_apply] at h1
  rw [RingHom.mem_ker, RingHom.coe_coe, map_sub, map_one, sub_eq_zero, genericMatrix_apply] at h0
  simpa [h0] using h1.symm

end TauCeti.DeligneTorus
