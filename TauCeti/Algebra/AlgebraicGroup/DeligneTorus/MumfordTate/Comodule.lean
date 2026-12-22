/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DeligneTorus.MumfordTate.Kernel
public import TauCeti.Algebra.AlgebraicGroup.DeligneTorus.Tate
public import TauCeti.Algebra.AlgebraicGroup.DeligneTorus.Tautological
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Adjoint.Centralizer.Coordinate
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Coordinate.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.PointSeparation
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule
public import TauCeti.Algebra.AlgebraicGroup.Representation.Coordinate
public import TauCeti.Algebra.AlgebraicGroup.Representation.VectorStabilizer
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Intertwiner
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Complex
import TauCeti.FieldTheory.IsAlgClosed.Units
import scripts.DocRoles

set_option doc.verso true

/-!
# Mumford–Tate groups of representations of the Deligne torus

A representation of the Deligne torus $`S` on a finite-dimensional real vector space $`M`, that is,
an $`S`-comodule, together with a basis $`b` of $`M` indexed by {forward_lean}`Fin d`, gives a
homomorphism $`h_b : S \to \operatorname{GL}_{d,\mathbb{R}}`
({forward}`TauCeti.DeligneTorus.comoduleDeligneHom`). Its target is the real extension of
$`\operatorname{GL}_{d,\mathbb{Q}}`, the general linear group of the rational structure spanned by
$`b`, so it has a Mumford–Tate group ({name}`TauCeti.DeligneTorus.mumfordTateHopfIdeal`).

This file computes the Mumford–Tate group in the basic examples.

* For a trivial representation, and in particular for the Tate comodule $`\mathbb{R}(0)`, the
  Mumford–Tate group is trivial; so is the Mumford–Tate group of any $`h` into
  $`\operatorname{GL}_0`.
* For the Tate comodule $`\mathbb{R}(m)` with $`m \ne 0`, on which a real point
  $`z \in \mathbb{C}^x` acts by $`|z|^{2m}`, the Mumford–Tate ideal is zero:
  $`\operatorname{MT} = \mathbb{G}_m = \operatorname{GL}_1`. For $`m = 1` this is $`\mathbb{Q}(1)`.
* An endomorphism of the representation whose matrix in the basis is rational puts the
  Mumford–Tate group inside the centralizer of that matrix; likewise a fixed vector whose
  coordinates in the basis are rational puts it inside the stabilizer of that vector.
* For the tautological representation of $`S` on $`\mathbb{C}`, in the basis $`(1, i)`, a real point
  $`a + b i` acts by the matrix $`[[a, -b], [b, a]]`. This is
  $`H_1(\mathbb{C}/\mathbb{Z}[i], \mathbb{Q})`. The multiplication by $`i` is an endomorphism of the
  representation, so the Mumford–Tate group lies in the centralizer of $`J = [[0, -1], [1, 0]]`:
  every entry of $`YJ - JY`, for $`Y` the generic matrix, lies in the Mumford–Tate ideal; in
  particular so do $`X_{11} - X_{22}` and $`X_{12} + X_{21}`, and the Mumford–Tate group is not all
  of $`\operatorname{GL}_2`.

## Main declarations

* {forward}`TauCeti.DeligneTorus.comoduleDeligneHom`: the homomorphism
  $`S \to \operatorname{GL}_{d,\mathbb{R}}` of an $`S`-comodule with a basis.
* {forward}`TauCeti.DeligneTorus.rationalCoordinateMap_comoduleDeligneHom_genericMatrix` and
  {forward}`TauCeti.DeligneTorus.map_genericMatrix_rationalCoordinateMap_comoduleDeligneHom`: its
  rational coordinate map sends the generic matrix to the coefficient matrix of the basis.
* {forward (full := TauCeti.DeligneTorus.mumfordTateHopfIdeal_comoduleDeligneHom_eq_augmentation_of_coact_eq_tmul_one)}`mumfordTateHopfIdeal_comoduleDeligneHom_eq_augmentation_of_coact_eq_tmul_one`
  and {forward}`TauCeti.DeligneTorus.mumfordTateHopfIdeal_tateComodule_zero_eq_augmentation`:
  trivial representations, such as $`\mathbb{R}(0)`, have trivial Mumford–Tate group.
* {forward}`TauCeti.DeligneTorus.centralizerHopfIdeal_le_mumfordTateHopfIdeal_comoduleDeligneHom`:
  the Mumford–Tate group lies in the centralizer of the matrix of an endomorphism defined over
  $`\mathbb{Q}`.
* {forward}`TauCeti.DeligneTorus.stabilizerHopfIdeal_le_mumfordTateHopfIdeal_comoduleDeligneHom`:
  the Mumford–Tate group lies in the stabilizer of a fixed vector defined over $`\mathbb{Q}`.
* {forward}`TauCeti.DeligneTorus.mumfordTateHopfIdeal_eq_augmentation_of_zero`: the Mumford–Tate
  group of any homomorphism into $`\operatorname{GL}_0` is trivial.
* {forward}`TauCeti.DeligneTorus.mumfordTateHopfIdeal_tateComodule_eq_bot`:
  $`\operatorname{MT}(\mathbb{Q}(m)) = \operatorname{GL}_1` for $`m \ne 0`.
* {forward}`TauCeti.DeligneTorus.centralizerHopfIdeal_le_mumfordTateHopfIdeal_tautologicalComodule`,
  {forward}`TauCeti.DeligneTorus.commutator_entry_mem_mumfordTateHopfIdeal_tautologicalComodule`,
  {forward}`TauCeti.DeligneTorus.genericMatrix_sub_mem_mumfordTateHopfIdeal_tautologicalComodule`,
  {forward}`TauCeti.DeligneTorus.genericMatrix_add_mem_mumfordTateHopfIdeal_tautologicalComodule`
  and {forward}`TauCeti.DeligneTorus.mumfordTateHopfIdeal_tautologicalComodule_ne_bot`: the
  Mumford–Tate group of $`H_1(\mathbb{C}/\mathbb{Z}[i], \mathbb{Q})` lies in the centralizer of
  $`J`, a proper subgroup of $`\operatorname{GL}_2`.

## References

* J. S. Milne, _Introduction to Shimura varieties_, §2, pp. 26–27, and the aside after
  Definition 2.16, p. 31.
-/

public section

open CategoryTheory _root_.CommHopfAlgCat TauCeti.CommHopfAlgCat TauCeti.GeneralLinear WithConv
open scoped TensorProduct

namespace TauCeti.DeligneTorus

/-- $`O(S)` as a $`\mathbb{Q}`-algebra through $`\mathbb{R}`, the target of the rational coordinate
maps. -/
private noncomputable local instance : Algebra ℚ S := Algebra.compHom S (algebraMap ℚ ℝ)

private local instance : IsScalarTower ℚ ℝ S := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

/-! ### The homomorphism of a comodule with a basis -/

section Comodule

variable {M : Type*} [AddCommGroup M] [Module ℝ M] {d : ℕ}

section Instance

variable [Comodule ℝ S M]

/-- *The homomorphism $`S \to \operatorname{GL}_{d,\mathbb{R}}` of a representation of the Deligne
torus with a basis*: for an {name}`S`-comodule {lean}`M` with a basis {lean}`b` indexed by
{lean}`Fin d`, the morphism
$`\mathbb{R} \otimes_{\mathbb{Q}} O(\operatorname{GL}_d) \longrightarrow O(S)` of commutative Hopf
$`\mathbb{R}`-algebras sending the generic matrix to the coefficient matrix of {lean}`b`
({forward}`TauCeti.DeligneTorus.comoduleDeligneHom_one_tmul_X`). Its target is the real extension of
the general linear group of the rational span of {lean}`b`. -/
noncomputable def comoduleDeligneHom (b : Module.Basis (Fin d) ℝ M) :
    baseChange (K := ℝ) (coordinateHopfAlgebra ℚ d) ⟶ _root_.CommHopfAlgCat.of ℝ S :=
  (coordinateHopfAlgebraBaseChangeIso ℚ ℝ d).hom ≫
    _root_.CommHopfAlgCat.ofHom (Comodule.coordinateBialgHom (H := S) b)

/-- The comorphism of {lean}`comoduleDeligneHom b` is the coordinate bialgebra map of {lean}`b`
after the identification
$`\mathbb{R} \otimes_{\mathbb{Q}} O(\operatorname{GL}_{d,\mathbb{Q}}) \cong O(\operatorname{GL}_{d,\mathbb{R}})`.
-/
theorem comoduleDeligneHom_hom (b : Module.Basis (Fin d) ℝ M) :
    (comoduleDeligneHom b).hom = (Comodule.coordinateBialgHom (H := S) b).comp
      (coordinateHopfAlgebraBaseChangeIso ℚ ℝ d).hom.hom := by
  rw [comoduleDeligneHom, _root_.CommHopfAlgCat.hom_comp, _root_.CommHopfAlgCat.hom_ofHom]

/-- {name}`comoduleDeligneHom` sends the generic entry $`X_{ij}` to the corresponding entry of the
coefficient matrix of the basis. -/
@[simp]
theorem comoduleDeligneHom_one_tmul_X (b : Module.Basis (Fin d) ℝ M) (i j : Fin d) :
    (comoduleDeligneHom b).hom ((1 : ℝ) ⊗ₜ[ℚ]
        coordinateHopfAlgebraAlgEquiv ℚ d (coordinateRingMap ℚ d (MvPolynomial.X (i, j)))) =
      Comodule.coefficientMatrix (C := S) b i j := by
  rw [comoduleDeligneHom_hom, BialgHom.comp_apply,
    coordinateHopfAlgebraBaseChangeIso_hom_one_tmul_X, Comodule.coordinateBialgHom_X]

/-- The rational coordinate map of {lean}`comoduleDeligneHom b` sends the generic matrix to the
coefficient matrix of the basis. -/
theorem rationalCoordinateMap_comoduleDeligneHom_genericMatrix (b : Module.Basis (Fin d) ℝ M)
    (i j : Fin d) :
    rationalCoordinateMap (comoduleDeligneHom b) (genericMatrix ℚ d i j) =
      Comodule.coefficientMatrix (C := S) b i j := by
  rw [rationalCoordinateMap_apply, genericMatrix_apply, comoduleDeligneHom_one_tmul_X]

/-- The rational coordinate map of {lean}`comoduleDeligneHom b` sends the generic matrix to the
coefficient matrix of the basis, as an equality of matrices. -/
theorem map_genericMatrix_rationalCoordinateMap_comoduleDeligneHom
    (b : Module.Basis (Fin d) ℝ M) :
    (genericMatrix ℚ d).map (rationalCoordinateMap (comoduleDeligneHom b)) =
      Comodule.coefficientMatrix (C := S) b := by
  ext i j
  exact rationalCoordinateMap_comoduleDeligneHom_genericMatrix b i j

/-- *Trivial representations have trivial Mumford–Tate group*: if {name}`S` acts trivially on
{lean}`M`, the Mumford–Tate ideal of {lean}`comoduleDeligneHom b` is the augmentation ideal. -/
theorem mumfordTateHopfIdeal_comoduleDeligneHom_eq_augmentation_of_coact_eq_tmul_one
    (b : Module.Basis (Fin d) ℝ M)
    (htriv : ∀ m : M, (‹Comodule ℝ S M›).coact m = m ⊗ₜ[ℝ] (1 : S)) :
    mumfordTateHopfIdeal (comoduleDeligneHom b) =
      HopfIdeal.augmentation ℚ (coordinateHopfAlgebra ℚ d) := by
  rw [mumfordTateHopfIdeal_eq_augmentation_iff]
  intro x
  simp [comoduleDeligneHom_hom,
    Comodule.coordinateBialgHom_eq_unit_comp_counit_of_coact_eq_tmul_one b htriv]

/-- *Endomorphisms defined over $`\mathbb{Q}` bound the Mumford–Tate group*: if a linear
endomorphism {lean}`f` of {lean}`M` commutes with the coaction, and its matrix in the basis
{lean}`b` is a rational matrix {lean}`A`, then the Mumford–Tate group of
{lean}`comoduleDeligneHom b` lies in the centralizer of {lean}`A` in $`\operatorname{GL}_d`. -/
theorem centralizerHopfIdeal_le_mumfordTateHopfIdeal_comoduleDeligneHom
    (b : Module.Basis (Fin d) ℝ M) (f : M →ₗ[ℝ] M)
    (hf : TensorProduct.map f LinearMap.id ∘ₗ (‹Comodule ℝ S M›).coact =
      (‹Comodule ℝ S M›).coact ∘ₗ f)
    (A : Matrix (Fin d) (Fin d) ℚ) (hA : A.map (algebraMap ℚ ℝ) = LinearMap.toMatrix b b f) :
    centralizerHopfIdeal (coordinateHopfAlgebra ℚ d)
        ((cotangentDualMatrixEquiv (k := ℚ) (n := d)).symm A) ≤
      mumfordTateHopfIdeal (comoduleDeligneHom b) := by
  rw [le_mumfordTateHopfIdeal_iff_toIdeal_le_rationalCoordinateKernel,
    centralizerHopfIdeal_toIdeal_eq_map_centralizerIdeal, LinearEquiv.apply_symm_apply,
    Ideal.map_le_iff_le_comap]
  let g : MvPolynomial (Fin d × Fin d) ℚ →ₐ[ℚ] S :=
    ((rationalCoordinateMap (comoduleDeligneHom b)).comp
      ((coordinateHopfAlgebraAlgEquiv ℚ d).toAlgHom.comp (coordinateRingMap ℚ d)).toRingHom
      ).toRatAlgHom
  suffices hg :
      Matrix.centralizerIdeal A ≤ RingHom.ker (g : MvPolynomial (Fin d × Fin d) ℚ →+* S) by
    intro x hx
    simpa [g, mem_rationalCoordinateKernel] using hg hx
  rw [Matrix.centralizerIdeal_le_ker_iff]
  have hX : (Matrix.mvPolynomialX (Fin d) (Fin d) ℚ).map g =
      Comodule.coefficientMatrix (C := S) b := by
    ext i j
    simp only [g, Matrix.map_apply, Matrix.mvPolynomialX_apply, RingHom.toRatAlgHom_apply,
      RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.comp_apply,
      AlgEquiv.coe_toAlgHom, ← genericMatrix_apply]
    exact rationalCoordinateMap_comoduleDeligneHom_genericMatrix b i j
  have hA' : A.map (algebraMap ℚ S) = (LinearMap.toMatrix b b f).map (algebraMap ℝ S) := by
    rw [← hA, Matrix.map_map, IsScalarTower.algebraMap_eq ℚ ℝ S, RingHom.coe_comp]
  rw [hX, hA', commute_iff_eq]
  exact (Module.Basis.map_coact_iff_coefficientMatrix _ _ _).mp hf

/-- *Fixed vectors defined over $`\mathbb{Q}` bound the Mumford–Tate group*: if the coaction fixes
the vector of {lean}`M` whose coordinates in the basis {lean}`b` are a rational vector {lean}`v`,
then the Mumford–Tate group of {lean}`comoduleDeligneHom b` lies in the stabilizer of {lean}`v` in
the standard representation of $`\operatorname{GL}_d`. -/
theorem stabilizerHopfIdeal_le_mumfordTateHopfIdeal_comoduleDeligneHom
    (b : Module.Basis (Fin d) ℝ M) (v : Fin d → ℚ)
    (hv : (‹Comodule ℝ S M›).coact (b.equivFun.symm (algebraMap ℚ ℝ ∘ v)) =
      b.equivFun.symm (algebraMap ℚ ℝ ∘ v) ⊗ₜ[ℝ] (1 : S)) :
    letI := standardComodule ℚ d
    Comodule.stabilizerHopfIdeal ℚ (coordinateHopfAlgebra ℚ d) v ≤
      mumfordTateHopfIdeal (comoduleDeligneHom b) := by
  let := standardComodule ℚ d
  -- the rational coordinate map of `comoduleDeligneHom b`, as a point of `GL_d` in `O(S)`
  let g : WithConv (coordinateHopfAlgebra ℚ d →ₐ[ℚ] S) :=
    toConv (rationalCoordinateMap (comoduleDeligneHom b)).toRatAlgHom
  have hg : (pointToGeneralLinear d g : Matrix (Fin d) (Fin d) S) =
      Comodule.coefficientMatrix (C := S) b := by
    rw [← map_genericMatrix_eq_coe_pointToGeneralLinear]
    exact map_genericMatrix_rationalCoordinateMap_comoduleDeligneHom b
  -- the coaction fixes `v` exactly when the coefficient matrix does
  have hfix : (Comodule.coefficientMatrix (C := S) b).mulVec (algebraMap ℚ S ∘ v) =
      algebraMap ℚ S ∘ v := by
    rw [IsScalarTower.algebraMap_eq ℚ ℝ S, RingHom.coe_comp, Function.comp_assoc]
    exact (b.coact_equivFun_symm_eq_tmul_one_iff _).mp hv
  have hker : rationalCoordinateKernel (comoduleDeligneHom b) =
      RingHom.ker (g.ofConv : coordinateHopfAlgebra ℚ d →+* S) := by
    ext x
    simp [mem_rationalCoordinateKernel, g]
  rw [le_mumfordTateHopfIdeal_iff_toIdeal_le_rationalCoordinateKernel, hker,
    Comodule.stabilizerHopfIdeal_le_ker_iff]
  apply (TensorProduct.piScalarRight ℚ S S (Fin d)).injective
  have := LinearMap.congr_fun (piScalarRight_comp_endOfPoint ℚ d g) ((1 : S) ⊗ₜ[ℚ] v)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at this
  rw [this, Matrix.GeneralLinearGroup.toLin_apply, Matrix.mulVecLin_apply, hg,
    TensorProduct.piScalarRight_one_tmul ℚ S (Fin d) v, hfix]

end Instance

/-- *The Tate comodule $`\mathbb{R}(0)` has trivial Mumford–Tate group.* -/
theorem mumfordTateHopfIdeal_tateComodule_zero_eq_augmentation (b : Module.Basis (Fin d) ℝ M) :
    letI := tateComodule M 0
    mumfordTateHopfIdeal (comoduleDeligneHom b) =
      HopfIdeal.augmentation ℚ (coordinateHopfAlgebra ℚ d) := by
  let := tateComodule M 0
  exact mumfordTateHopfIdeal_comoduleDeligneHom_eq_augmentation_of_coact_eq_tmul_one b fun m ↦ by
    rw [tateComodule_coact_apply, zpow_zero, GroupLike.val_one]

/-- *$`\operatorname{MT}(\mathbb{Q}(m)) = \operatorname{GL}_1` for $`m \ne 0`.* The Tate comodule
$`\mathbb{R}(m)`, on which a point of {name}`S` acts by the {lean}`m`-th power of its norm, has zero
Mumford–Tate ideal in every basis. For $`m = 1` this is the Hodge structure $`\mathbb{Q}(1)` of type
$`(-1, -1)`. -/
theorem mumfordTateHopfIdeal_tateComodule_eq_bot {m : ℤ} (hm : m ≠ 0)
    (b : Module.Basis (Fin 1) ℝ M) :
    letI := tateComodule M m
    mumfordTateHopfIdeal (comoduleDeligneHom b) = ⊥ := by
  let := tateComodule M m
  -- The values of the norm on complex points of `S` are all of `ℂˣ`, so the rational coordinate
  -- map of `comoduleDeligneHom b` is injective by the Zariski density of `GL₁(ℚ)`.
  refine eq_bot_iff.mpr fun x hx ↦ HopfIdeal.mem_bot.mpr ?_
  have hx0 : (comoduleDeligneHom b).hom ((1 : ℝ) ⊗ₜ[ℚ] x) = 0 :=
    mem_rationalCoordinateKernel.mp
      (mumfordTateHopfIdeal_toIdeal_le_rationalCoordinateKernel _ hx)
  have hcoef : Comodule.coefficientMatrix (C := S) b 0 0 =
      ((normGroupLike ^ m : GroupLike ℝ S) : S) := by
    simp [Comodule.coefficientMatrix_apply]
  refine eq_of_forall_generalLinearToPoint_apply_eq fun g ↦ ?_
  rw [map_zero]
  -- a complex point of `S` whose norm has `m`-th power `det g`
  obtain ⟨w, hw : w ^ m = _⟩ :=
    IsRootableBy.surjective_pow ℂˣ ℤ hm (Units.map (algebraMap ℚ ℂ).toMonoidHom g.det)
  let p : WithConv (S →ₐ[ℝ] ℂ) := (complexSplitting ℂ).symm (w, 1)
  let φ : coordinateHopfAlgebra ℚ 1 →ₐ[ℚ] ℂ :=
    ((p.ofConv.comp (comoduleDeligneHom b).hom.toAlgHom).restrictScalars ℚ).comp
      Algebra.TensorProduct.includeRight
  have hp : norm ℂ p = w := by
    apply Units.ext
    rw [coe_norm_eq_mul, MulEquiv.apply_symm_apply, Units.val_one, mul_one]
  have hφ : φ = (Algebra.ofId ℚ ℂ).comp (generalLinearToPoint 1 g).ofConv := by
    refine coordinateHopfAlgebra_algHom_ext ℚ 1 fun i j ↦ ?_
    obtain rfl := Subsingleton.elim i 0
    obtain rfl := Subsingleton.elim j 0
    simp only [φ, AlgHom.comp_apply, Algebra.TensorProduct.includeRight_apply,
      AlgHom.restrictScalars_apply, BialgHom.coe_toAlgHom]
    rw [comoduleDeligneHom_one_tmul_X, hcoef, apply_normGroupLike_zpow, hp, hw]
    simp
  have := DFunLike.congr_fun hφ x
  simp only [φ, AlgHom.comp_apply, Algebra.TensorProduct.includeRight_apply,
    AlgHom.restrictScalars_apply, BialgHom.coe_toAlgHom, hx0, map_zero] at this
  exact (algebraMap ℚ ℂ).injective (by simpa using this.symm)

end Comodule

/-- *The Mumford–Tate group of a homomorphism into $`\operatorname{GL}_0` is trivial*:
$`O(\operatorname{GL}_0) = \mathbb{Q}`, so every homomorphism
$`S \to \operatorname{GL}_{0,\mathbb{R}}` is trivial. -/
theorem mumfordTateHopfIdeal_eq_augmentation_of_zero
    (h : baseChange (K := ℝ) (coordinateHopfAlgebra ℚ 0) ⟶ _root_.CommHopfAlgCat.of ℝ S) :
    mumfordTateHopfIdeal h = HopfIdeal.augmentation ℚ (coordinateHopfAlgebra ℚ 0) := by
  rw [mumfordTateHopfIdeal_eq_augmentation_iff]
  have key : h.hom.toAlgHom = (Algebra.ofId ℝ S).comp (Bialgebra.counitAlgHom ℝ _) :=
    Algebra.TensorProduct.ext (Subsingleton.elim _ _)
      (coordinateHopfAlgebra_algHom_ext ℚ 0 fun i ↦ i.elim0)
  intro x
  simpa using DFunLike.congr_fun key x

/-! ### The tautological representation on $`\mathbb{C}` -/

/-- *The Mumford–Tate group of $`H_1(\mathbb{C}/\mathbb{Z}[i], \mathbb{Q})` lies in the centralizer
of $`J`.* In the basis $`(1, i)` of the tautological representation of {name}`S` on $`\mathbb{C}`,
through which a real point $`a + b i` acts by $`[[a, -b], [b, a]]`, the Mumford–Tate group is
contained in the centralizer of $`J = [[0, -1], [1, 0]]` in $`\operatorname{GL}_2`, the torus
$`\operatorname{Res}_{\mathbb{Q}(i)/\mathbb{Q}} \mathbb{G}_m`: multiplication by $`i` is an
endomorphism of the representation. -/
theorem centralizerHopfIdeal_le_mumfordTateHopfIdeal_tautologicalComodule :
    letI := tautologicalComodule
    centralizerHopfIdeal (coordinateHopfAlgebra ℚ 2)
        ((cotangentDualMatrixEquiv (k := ℚ) (n := 2)).symm !![0, -1; 1, 0]) ≤
      mumfordTateHopfIdeal (comoduleDeligneHom Complex.basisOneI) := by
  let := tautologicalComodule
  refine centralizerHopfIdeal_le_mumfordTateHopfIdeal_comoduleDeligneHom _ _
    (map_mulLeft_comp_tautologicalComodule_coact Complex.I) _ ?_
  rw [Algebra.toMatrix_lmul_eq, Algebra.leftMulMatrix_complex]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- *The entries of $`YJ - JY` lie in the Mumford–Tate ideal of
$`H_1(\mathbb{C}/\mathbb{Z}[i], \mathbb{Q})`*, where $`Y` is the generic matrix of
$`\operatorname{GL}_2` and $`J = [[0, -1], [1, 0]]` is the matrix of multiplication by {lean}`i`. -/
theorem commutator_entry_mem_mumfordTateHopfIdeal_tautologicalComodule (i j : Fin 2) :
    letI := tautologicalComodule
    (genericMatrix ℚ 2 * (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℚ).map (algebraMap ℚ _) -
        (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℚ).map (algebraMap ℚ _) * genericMatrix ℚ 2 :
        Matrix (Fin 2) (Fin 2) (coordinateHopfAlgebra ℚ 2)) i j ∈
      mumfordTateHopfIdeal (comoduleDeligneHom Complex.basisOneI) := by
  let := tautologicalComodule
  exact centralizerHopfIdeal_le_mumfordTateHopfIdeal_tautologicalComodule
    (commutator_entry_mem_centralizerHopfIdeal _ i j)

/-- *$`X_{11} - X_{22}` lies in the Mumford–Tate ideal of
$`H_1(\mathbb{C}/\mathbb{Z}[i], \mathbb{Q})`.* -/
theorem genericMatrix_sub_mem_mumfordTateHopfIdeal_tautologicalComodule :
    letI := tautologicalComodule
    genericMatrix ℚ 2 0 0 - genericMatrix ℚ 2 1 1 ∈
      mumfordTateHopfIdeal (comoduleDeligneHom Complex.basisOneI) := by
  let := tautologicalComodule
  rw [← HopfIdeal.mem_toIdeal]
  convert neg_mem (HopfIdeal.mem_toIdeal.mpr
    (commutator_entry_mem_mumfordTateHopfIdeal_tautologicalComodule 0 1)) using 1
  simp [Matrix.mul_apply]
  abel

/-- *$`X_{12} + X_{21}` lies in the Mumford–Tate ideal of
$`H_1(\mathbb{C}/\mathbb{Z}[i], \mathbb{Q})`.* -/
theorem genericMatrix_add_mem_mumfordTateHopfIdeal_tautologicalComodule :
    letI := tautologicalComodule
    genericMatrix ℚ 2 0 1 + genericMatrix ℚ 2 1 0 ∈
      mumfordTateHopfIdeal (comoduleDeligneHom Complex.basisOneI) := by
  let := tautologicalComodule
  convert commutator_entry_mem_mumfordTateHopfIdeal_tautologicalComodule 0 0 using 1
  simp [Matrix.mul_apply]

/-- *The Mumford–Tate group of $`H_1(\mathbb{C}/\mathbb{Z}[i], \mathbb{Q})` is not all of
$`\operatorname{GL}_2`*: its ideal contains the nonzero function $`X_{11} - X_{22}`. -/
theorem mumfordTateHopfIdeal_tautologicalComodule_ne_bot :
    letI := tautologicalComodule
    mumfordTateHopfIdeal (comoduleDeligneHom Complex.basisOneI) ≠ ⊥ := by
  let := tautologicalComodule
  intro h
  have hmem := genericMatrix_sub_mem_mumfordTateHopfIdeal_tautologicalComodule
  rw [h, HopfIdeal.mem_bot, sub_eq_zero] at hmem
  let g : GL (Fin 2) ℚ := Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.diagonal ![1, 2])
    (by simp)
  have := congr((generalLinearToPoint 2 g).ofConv $hmem)
  simp [genericMatrix_apply, g] at this

end TauCeti.DeligneTorus
