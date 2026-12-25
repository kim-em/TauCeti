/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- `Matrix.GeneralLinearGroup.upperRightHom` and `Matrix.GeneralLinearGroup.scalar` occur in the
-- statements below, and this module re-exports `GeneralLinearGroup.Defs`, which supplies the `GL`
-- notation, the coercion of an element of `GL n R` to a function on indices, and
-- `Matrix.GeneralLinearGroup.det`.
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
-- The elliptic conjugacy obstruction is stated in terms of the characteristic polynomial.
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
-- `Subgroup.index` occurs in the statements below.
public import Mathlib.GroupTheory.Index
-- `Matrix.BlockTriangular` occurs in the statement of `TauCeti.blockTriangular_id_iff`.
public import Mathlib.LinearAlgebra.Matrix.Block
-- The general upper-triangular group specializes to `TauCeti.GL2Borel` below.
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic
-- Non-public: the order of `GL₂` over a finite field, and the number of units of a finite field,
-- are used only inside the counting proofs, so downstream importers do not pay for them.
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import TauCeti.LinearAlgebra.Matrix.Charpoly.Block
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import scripts.DocRoles

set_option doc.verso true

/-!
# The Borel subgroup of $`\operatorname{GL}_2`

The *Borel subgroup* $`B` of $`\operatorname{GL}_2` is the {lean}`Fin 2` specialization of
{name}`TauCeti.upperTriangularGroup`, the subgroup of invertible upper-triangular matrices. It is
the standard minimal parabolic: over a finite field it is the subgroup from which the principal
series $`\operatorname{Ind}_B^{\operatorname{GL}_2}(\alpha \otimes \beta)` is induced, and its index
$`q + 1` is the dimension of that induced representation.

Everything except the two counting results is proved over an arbitrary commutative ring, where the
subgroup already makes sense: upper-triangular matrices are closed under multiplication, and the
inverse of an invertible one is again upper triangular by
{name}`Matrix.blockTriangular_inv_of_blockTriangular`. The constructor
{forward}`TauCeti.GL2Borel.mk`, which does not mention the subgroup, needs only a ring. Two facts
organize the subgroup:

* the two diagonal entries of an element of $`B` are units, and reading them off is a *group
  homomorphism* {forward}`TauCeti.GL2Borel.diag` $`B \to R^x \times R^x`, the diagonal projection;
  it is split by the *split torus* $`T`, the diagonal matrices {forward}`TauCeti.GL2Borel.torusHom`
  $`R^x \times R^x \to B`, which is a section of it, and it is by composing with
  {forward}`TauCeti.GL2Borel.diag` that a pair of characters $`\alpha, \beta` of $`R^x` inflates to
  a character of $`B`;
* the kernel of the diagonal projection is the *unipotent radical* $`U`, the image of
  {forward}`TauCeti.GL2Borel.unipotentHom`, and every element of $`B` factors as a torus element
  times a unipotent one ({forward}`TauCeti.GL2Borel.eq_torusHom_mul_unipotentHom`) — the
  decomposition $`B = T U`. Coordinatewise this is the bijection
  $`B \simeq (R^x \times R^x) \times R` ({forward}`TauCeti.GL2Borel.equivProd`), the upper-right
  entry being the free coordinate.

Over a finite field with $`q` elements these give $`|B| = q (q - 1)^2` and hence
$`[\operatorname{GL}_2(\mathbb{F}_q) : B] = q + 1`, the number of points of the projective line.

The kernel of the upper-left diagonal coordinate is the subgroup {forward}`TauCeti.GL2Gamma1` of
matrices {forward_lean}`!![1, b; 0, d]`, of relative index $`\#R^x` in $`B`. Over $`\mathbb{Z} / N`,
the congruence subgroups $`\Gamma_0(N)` and $`\Gamma_1(N)` are the preimages of $`B` and
{forward}`TauCeti.GL2Gamma1` under the reduction
$`\operatorname{SL}(2, \mathbb{Z}) \to \operatorname{GL}_2(\mathbb{Z} / N)`, and these are the
levels of the modular curves $`X_0(N)` and $`X_1(N)`; both map onto the units under the determinant.

## Main definitions

* {forward}`TauCeti.GL2Borel` $`R`: the upper-triangular subgroup of
  $`\operatorname{GL}(\operatorname{Fin}(2), R)`.
* {forward}`TauCeti.GL2Borel.mk`: the element of $`\operatorname{GL}(\operatorname{Fin}(2), R)` with
  prescribed diagonal units and upper-right entry; it lies in {forward}`TauCeti.GL2Borel` $`R`.
* {forward}`TauCeti.GL2Borel.diag`: the two diagonal entries of an element of the Borel subgroup, as
  a homomorphism to $`R^x \times R^x`, and {forward}`TauCeti.GL2Borel.torusHom`, the split torus,
  its homomorphic section.
* {forward}`TauCeti.GL2Borel.unipotentHom`: the unipotent radical,
  {name}`Matrix.GeneralLinearGroup.upperRightHom` seen as an additive character valued in the Borel
  subgroup.
* {forward}`TauCeti.GL2Borel.equivProd`: the bijection $`B \simeq (R^x \times R^x) \times R`.
* {forward}`TauCeti.GL2Gamma1` $`R`: the subgroup of $`\operatorname{GL}(\operatorname{Fin}(2), R)`
  of matrices {forward_lean}`!![1, b; 0, d]`.

## Main results

* {forward}`TauCeti.GL2Borel.mem_iff_exists_mk`: an element of $`\operatorname{GL}_2` is upper
  triangular exactly when it is {forward_lean}`!![a, b; 0, d]` for units $`a`, $`d`.
* {forward}`TauCeti.GL2Borel.mem_ker_diag_iff`: the kernel of {forward}`TauCeti.GL2Borel.diag` is
  the unipotent radical, the image of {forward}`TauCeti.GL2Borel.unipotentHom`.
* {forward}`TauCeti.GL2Borel.eq_torusHom_mul_unipotentHom`: the decomposition $`B = T U`.
* {forward}`TauCeti.GL2Borel.det_diag`: the determinant of an element of $`B` is the product of its
  two diagonal entries.
* {forward}`TauCeti.GL2Borel.exists_det_sub_algebraMap_eq_zero`: a matrix with an upper-triangular
  conjugate has an eigenvalue in the base ring.
* {forward}`TauCeti.GL2Borel.card_eq`: $`|B| = q (q - 1)^2` over a finite field with $`q` elements.
* {forward}`TauCeti.GL2Borel.index_eq`: $`[\operatorname{GL}_2(\mathbb{F}_q) : B] = q + 1`.
* {forward}`TauCeti.GL2Gamma1.relIndex_GL2Borel`: $`[B : \Gamma_1] = \#R^x`.
* {forward}`TauCeti.GL2Borel.map_det`, {forward}`TauCeti.GL2Gamma1.map_det`: the determinant maps
  $`B` and $`\Gamma_1` onto $`R^x`.

## Implementation notes

The name follows the {lit}`GL2` prefix shared by this family of objects
({forward}`TauCeti.GL2Borel`,
{name (scope := "TauCeti.RepresentationTheory.CharacterTable.GL2.PrincipalSeries.Basic")}`TauCeti.GL2PrincipalSeries`,
{name (scope := "TauCeti.RepresentationTheory.CharacterTable.GL2.Steinberg")}`TauCeti.GL2Steinberg`,
{name (scope := "TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.NonSplitTorus.Basic")}`TauCeti.GL2NonSplitTorus`),
rather than being placed in the {name}`Matrix.GeneralLinearGroup` namespace.

The subgroup is the {lean}`Fin 2` specialization of {name}`TauCeti.upperTriangularGroup`. Its public
membership lemma is nevertheless stated as the concrete condition $`g(1, 0) = 0`, because that is
what the coordinate proofs below use; {forward}`TauCeti.blockTriangular_id_iff` identifies this
condition with the general upper-triangular predicate.

## References

* W. Fulton and J. Harris, _Representation Theory: A First Course_, GTM 129, §5.2.
-/

public section

namespace TauCeti

open Matrix

universe u

/-- In size $`2`, block triangularity for {lean}`id : Fin 2 → Fin 2` is the single vanishing
condition on the lower-left entry. -/
@[simp]
theorem blockTriangular_id_iff {R : Type u} [Zero R] {M : Matrix (Fin 2) (Fin 2) R} :
    M.BlockTriangular id ↔ M 1 0 = 0 := by
  refine ⟨fun h => h (by decide), fun h i j hij => ?_⟩
  fin_cases i <;> fin_cases j <;> simp_all

namespace GL2Borel

section Ring

variable {R : Type u} [Ring R]

/-- The invertible upper-triangular matrix {forward_lean}`!![a, b; 0, d]` with prescribed diagonal
units {lean}`a`, {lean}`d` and prescribed upper-right entry {lean}`b`. -/
def mk (a d : Rˣ) (b : R) : GL (Fin 2) R where
  val := !![(a : R), b; 0, (d : R)]
  -- The inverse is written out, so no invertibility side condition is discharged twice.
  inv := !![((a⁻¹ : Rˣ) : R), -((a⁻¹ : Rˣ) * b * (d⁻¹ : Rˣ)); 0, ((d⁻¹ : Rˣ) : R)]
  val_inv := by
    rw [Matrix.mul_fin_two, Matrix.one_fin_two]
    congr 1
    simp [mul_assoc]
  inv_val := by
    rw [Matrix.mul_fin_two, Matrix.one_fin_two]
    congr 1
    simp [mul_assoc]

@[simp]
theorem coe_mk (a d : Rˣ) (b : R) :
    ((mk a d b : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) = !![(a : R), b; 0, (d : R)] :=
  (rfl)

/-- Upper-triangular matrices multiply diagonal entry by diagonal entry, and the upper-right entry
of the product is {lean}`a * b' + b * d'`. -/
@[simp]
theorem mk_mul_mk (a d a' d' : Rˣ) (b b' : R) :
    (mk a d b * mk a' d' b' : GL (Fin 2) R) = mk (a * a') (d * d') (a * b' + b * d') := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The identity matrix is {lean}`!![1, 0; 0, 1]`. -/
@[simp]
theorem mk_one_one_zero : (mk 1 1 0 : GL (Fin 2) R) = 1 := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  fin_cases i <;> fin_cases j <;> simp

/-- The inverse of {forward_lean}`!![a, b; 0, d]` is
$`\begin{pmatrix} a^{-1} & -a^{-1} b d^{-1} \\ 0 & d^{-1} \end{pmatrix}`. -/
@[simp]
theorem inv_mk (a d : Rˣ) (b : R) :
    (mk a d b : GL (Fin 2) R)⁻¹ = mk a⁻¹ d⁻¹ (-((a⁻¹ : Rˣ) * b * (d⁻¹ : Rˣ))) :=
  inv_eq_of_mul_eq_one_right <| by simp [← mul_assoc]

end Ring

end GL2Borel

section CommRing

variable (R : Type u) [CommRing R]

/-- The *Borel subgroup* of $`\operatorname{GL}_2`, obtained by specializing the general
upper-triangular subgroup to {lean}`Fin 2`. -/
abbrev GL2Borel : Subgroup (GL (Fin 2) R) := upperTriangularGroup (Fin 2) R

namespace GL2Borel

variable {R}

theorem mem_iff {g : GL (Fin 2) R} :
    g ∈ GL2Borel R ↔ (g : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 :=
  UpperTriangularGroup.mem_iff.trans blockTriangular_id_iff

/-- No conjugate of an invertible two-by-two matrix over a commutative ring with irreducible
characteristic polynomial lies in the upper-triangular subgroup. -/
theorem conj_notMem_of_irreducible_charpoly {g : GL (Fin 2) R} (hg : Irreducible g.val.charpoly)
    (y : GL (Fin 2) R) : y * g * y⁻¹ ∉ GL2Borel R := by
  intro hy
  let A := (y * g * y⁻¹).val
  have hA : Irreducible A.charpoly := by simpa [A, Matrix.coe_units_inv] using hg
  obtain ⟨j, i, hj, hi, hne⟩ := Matrix.exists_ne_zero_of_irreducible_charpoly
    (p := fun j : Fin 2 ↦ j = 1) hA ⟨1, rfl⟩ ⟨0, by decide⟩
  have hi0 : i = 0 := by fin_cases i <;> simp_all
  subst j
  subst i
  exact hne (mem_iff.mp hy)

/-- The lower-left entry of an element of the Borel subgroup vanishes. -/
@[simp]
theorem apply_one_zero (g : GL2Borel R) :
    ((g : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 :=
  mem_iff.mp g.property

variable (R)

/-- The unipotent radical sits inside the Borel subgroup:
{name}`Matrix.GeneralLinearGroup.upperRightHom` sends {lean}`b` to {lean}`!![1, b; 0, 1]`. -/
theorem upperRightHom_mem (b : R) :
    Matrix.GeneralLinearGroup.upperRightHom b ∈ GL2Borel R := by
  apply mem_iff.mpr
  simp [Matrix.GeneralLinearGroup.upperRightHom]

/-- The scalar matrices sit inside the Borel subgroup. -/
theorem scalar_mem (u : Rˣ) : Matrix.GeneralLinearGroup.scalar (Fin 2) u ∈ GL2Borel R := by
  apply mem_iff.mpr
  simp [Matrix.scalar_apply]

variable {R}

theorem mk_mem (a d : Rˣ) (b : R) : mk a d b ∈ GL2Borel R := by
  apply mem_iff.mpr
  simp

/-- The *diagonal projection*: the general diagonal projection specialized to {lean}`Fin 2`, with
its two coordinates packaged as a pair of units. -/
def diag : GL2Borel R →* Rˣ × Rˣ :=
  (MonoidHom.mk' (fun t : Fin 2 → Rˣ ↦ (t 0, t 1)) fun _ _ ↦ rfl).comp
    (UpperTriangularGroup.diag (m := Fin 2) (R := R))

/-- The pair-valued diagonal projection is the two-coordinate packaging of the general diagonal
projection. -/
theorem diag_eq (g : GL2Borel R) :
    diag g = (UpperTriangularGroup.diag g 0, UpperTriangularGroup.diag g 1) :=
  (rfl)

@[simp]
theorem diag_fst_val (g : GL2Borel R) :
    (((diag g).1 : Rˣ) : R) = ((g : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 0 0 :=
  by
    rw [diag, MonoidHom.comp_apply]
    exact UpperTriangularGroup.diag_apply_val g 0

@[simp]
theorem diag_snd_val (g : GL2Borel R) :
    (((diag g).2 : Rˣ) : R) = ((g : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 1 :=
  by
    rw [diag, MonoidHom.comp_apply]
    exact UpperTriangularGroup.diag_apply_val g 1

@[simp]
theorem diag_mk (a d : Rˣ) (b : R) : diag ⟨mk a d b, mk_mem a d b⟩ = (a, d) := by
  ext <;> simp

/-- The determinant of an element of the Borel subgroup is the product of the two torus
coordinates. -/
@[simp]
theorem det_diag (g : GL2Borel R) :
    Matrix.GeneralLinearGroup.det (g : GL (Fin 2) R) = (diag g).1 * (diag g).2 := by
  ext
  rw [Units.val_mul, diag_fst_val, diag_snd_val, Matrix.GeneralLinearGroup.val_det_apply,
    Matrix.det_of_isUpperTriangular (blockTriangular_id_iff.mpr (apply_one_zero g)),
    Fin.prod_univ_two]

/-- The determinant of {forward_lean}`!![a, b; 0, d]` is $`a \cdot d`. -/
@[simp]
theorem det_mk (a d : Rˣ) (b : R) : Matrix.GeneralLinearGroup.det (mk a d b) = a * d := by
  simpa using det_diag ⟨mk a d b, mk_mem a d b⟩

/-- The *split torus* $`T`, as a homomorphic section of {name}`TauCeti.GL2Borel.diag`: the diagonal
matrix {forward_lean}`!![a, 0; 0, d]`. Its existence is what upgrades the bijection
{forward}`TauCeti.GL2Borel.equivProd` to a genuine splitting $`B = T U`. -/
def torusHom : Rˣ × Rˣ →* GL2Borel R :=
  (UpperTriangularGroup.diagonalHom (m := Fin 2) (R := R)).comp <|
    MonoidHom.mk' (fun p : Rˣ × Rˣ ↦ ![p.1, p.2]) fun _ _ ↦ by
      funext i
      fin_cases i <;> rfl

@[simp]
theorem coe_torusHom (p : Rˣ × Rˣ) :
    ((torusHom p : GL2Borel R) : GL (Fin 2) R) = mk p.1 p.2 0 := by
  refine Matrix.GeneralLinearGroup.ext fun i j => ?_
  simp only [torusHom, MonoidHom.comp_apply]
  rw [UpperTriangularGroup.coe_diagonalHom, coe_mk]
  fin_cases i <;> fin_cases j <;> simp

@[simp]
theorem diag_torusHom (p : Rˣ × Rˣ) : diag (torusHom p) = p := by
  ext <;> simp

/-- The diagonal projection is surjective: the diagonal matrix {forward_lean}`!![a, 0; 0, d]`
realizes $`(a, d)`. -/
theorem diag_surjective : Function.Surjective (diag (R := R)) := fun p ↦
  ⟨torusHom p, diag_torusHom p⟩

/-- The *unipotent radical* $`U`, as an additive character valued in the Borel subgroup: $`b` is
sent to {forward_lean}`!![1, b; 0, 1]`. It is {name}`Matrix.GeneralLinearGroup.upperRightHom` with
its codomain restricted to $`B`. -/
def unipotentHom : AddChar R (GL2Borel R) where
  toFun b := ⟨Matrix.GeneralLinearGroup.upperRightHom b, upperRightHom_mem R b⟩
  map_zero_eq_one' := Subtype.ext (Matrix.GeneralLinearGroup.upperRightHom.map_zero_eq_one)
  map_add_eq_mul' a b :=
    Subtype.ext (Matrix.GeneralLinearGroup.upperRightHom.map_add_eq_mul a b)

@[simp]
theorem coe_unipotentHom (b : R) :
    ((unipotentHom b : GL2Borel R) : GL (Fin 2) R) = Matrix.GeneralLinearGroup.upperRightHom b :=
  (rfl)

/-- The unipotent radical is diagonally trivial: both diagonal entries of {lean}`!![1, b; 0, 1]`
are $`1`. -/
@[simp]
theorem diag_unipotentHom (b : R) : diag (unipotentHom b) = 1 := by
  ext <;> simp [Matrix.GeneralLinearGroup.upperRightHom]

/-- The kernel of the diagonal projection is the *unipotent radical*: the elements of the Borel
subgroup with both diagonal entries $`1`, that is, the image of
{name}`TauCeti.GL2Borel.unipotentHom`. -/
theorem mem_ker_diag_iff (g : GL2Borel R) :
    g ∈ (diag (R := R)).ker ↔ ∃ b : R, g = unipotentHom b := by
  constructor
  · intro hg
    refine ⟨((g : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 0 1, ?_⟩
    have h₀ : ((g : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 0 0 = 1 := by
      have := congrArg (fun p : Rˣ × Rˣ => ((p.1 : Rˣ) : R)) (MonoidHom.mem_ker.mp hg)
      simpa using this
    have h₁ : ((g : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 1 = 1 := by
      have := congrArg (fun p : Rˣ × Rˣ => ((p.2 : Rˣ) : R)) (MonoidHom.mem_ker.mp hg)
      simpa using this
    refine Subtype.ext (Matrix.GeneralLinearGroup.ext fun i j => ?_)
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.GeneralLinearGroup.upperRightHom, h₀, h₁, apply_one_zero g]
  · rintro ⟨b, rfl⟩
    exact MonoidHom.mem_ker.mpr (diag_unipotentHom b)

/-- *The Borel subgroup is $`T U`*: every element of $`B` is the diagonal matrix carrying its two
torus coordinates times the unipotent matrix carrying the remaining upper-right coordinate. -/
theorem eq_torusHom_mul_unipotentHom (g : GL2Borel R) :
    g = torusHom (diag g) *
      unipotentHom ((((diag g).1⁻¹ : Rˣ) : R) *
        ((g : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 0 1) := by
  -- The upper-right entry is the only one that needs the torus coordinate cancelled off.
  have h : ((g : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 0 0 *
      (((UpperTriangularGroup.diag g 0)⁻¹ : Rˣ) *
        ((g : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 0 1)
      = ((g : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 0 1 := by
    rw [← UpperTriangularGroup.diag_apply_val g 0]
    exact Units.mul_inv_cancel_left _ _
  refine Subtype.ext (Matrix.GeneralLinearGroup.ext fun i j => ?_)
  fin_cases i <;> fin_cases j <;>
    simp [diag_eq, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.GeneralLinearGroup.upperRightHom, h]

/-- *Coordinates on the Borel subgroup*: an element of $`B` is exactly a pair of diagonal units
together with a free upper-right entry. This is the set-level form of the decomposition
{name}`TauCeti.GL2Borel.eq_torusHom_mul_unipotentHom` into the split torus and the unipotent
radical; it is what the cardinality count below runs on. -/
def equivProd : GL2Borel R ≃ (Rˣ × Rˣ) × R where
  toFun g := (diag g, ((g : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 0 1)
  invFun p := ⟨mk p.1.1 p.1.2 p.2, mk_mem _ _ _⟩
  left_inv g := by
    refine Subtype.ext (Matrix.GeneralLinearGroup.ext fun i j => ?_)
    rw [coe_mk, Matrix.eta_fin_two ((g : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R)]
    simp [apply_one_zero g]
  right_inv p := by
    apply Prod.ext
    · exact diag_mk _ _ _
    · rfl

@[simp]
theorem equivProd_apply (g : GL2Borel R) :
    equivProd g = (diag g, ((g : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 0 1) :=
  (rfl)

@[simp]
theorem equivProd_symm_apply (p : (Rˣ × Rˣ) × R) :
    (equivProd (R := R)).symm p = ⟨mk p.1.1 p.1.2 p.2, mk_mem _ _ _⟩ :=
  (rfl)

/-- *Normal form*: an element of $`\operatorname{GL}_2` is upper triangular exactly when it is
{forward_lean}`!![a, b; 0, d]` for two units $`a`, $`d` and a scalar $`b`. -/
theorem mem_iff_exists_mk {g : GL (Fin 2) R} :
    g ∈ GL2Borel R ↔ ∃ (a d : Rˣ) (b : R), g = mk a d b := by
  refine ⟨fun hg => ⟨(diag ⟨g, hg⟩).1, (diag ⟨g, hg⟩).2,
    (g : Matrix (Fin 2) (Fin 2) R) 0 1, ?_⟩, ?_⟩
  · exact congrArg Subtype.val ((equivProd (R := R)).symm_apply_apply ⟨g, hg⟩).symm
  · rintro ⟨a, d, b, rfl⟩
    exact mk_mem a d b

/-- If some conjugate of {lean}`u : GL (Fin 2) R` is upper triangular then {lean}`u` has an
eigenvalue in the base ring: writing $`a` for the upper-left entry of that conjugate,
$`\det (u - a) = 0`. This is the eigenvalue that an element of the non-split torus has to be shown
not to have. -/
theorem exists_det_sub_algebraMap_eq_zero {u g : GL (Fin 2) R}
    (h : g * u * g⁻¹ ∈ GL2Borel R) :
    ∃ a : R,
      ((u : Matrix (Fin 2) (Fin 2) R) - algebraMap R (Matrix (Fin 2) (Fin 2) R) a).det = 0 := by
  obtain ⟨N, hN⟩ : ∃ N : Matrix (Fin 2) (Fin 2) R,
      ((g * u * g⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) = N := ⟨_, rfl⟩
  refine ⟨N 0 0, ?_⟩
  -- A scalar matrix is central, so conjugating `u - a` conjugates `u` and leaves `a` alone.
  have hgc : (g : Matrix (Fin 2) (Fin 2) R) * algebraMap R (Matrix (Fin 2) (Fin 2) R) (N 0 0) *
      ((g⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) =
      algebraMap R (Matrix (Fin 2) (Fin 2) R) (N 0 0) := by
    rw [← Algebra.commutes (N 0 0) (g : Matrix (Fin 2) (Fin 2) R), mul_assoc, ← Units.val_mul,
      mul_inv_cancel, Units.val_one, mul_one]
  have key : (g : Matrix (Fin 2) (Fin 2) R) *
      ((u : Matrix (Fin 2) (Fin 2) R) - algebraMap R (Matrix (Fin 2) (Fin 2) R) (N 0 0)) *
      ((g⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) =
      N - algebraMap R (Matrix (Fin 2) (Fin 2) R) (N 0 0) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hgc, ← hN, Units.val_mul, Units.val_mul]
  have h10 : N 1 0 = 0 := by rw [← hN]; exact mem_iff.mp h
  rw [← Matrix.det_units_conj g, key, Matrix.det_fin_two]
  simp [Matrix.sub_apply, Matrix.algebraMap_matrix_apply, h10]

variable (R)

/-- The Borel subgroup is proper: the swap {lean}`!![0, 1; 1, 0]` is invertible but not upper
triangular. -/
theorem ne_top [Nontrivial R] : GL2Borel R ≠ ⊤ := by
  have hdet : IsUnit (Matrix.det !![(0 : R), 1; 1, 0]) := by
    simp [Matrix.det_fin_two_of]
  intro h
  have : Matrix.GeneralLinearGroup.mk'' _ hdet ∈ GL2Borel R := h ▸ Subgroup.mem_top _
  rw [mem_iff] at this
  simp at this

variable {R}

/-- The Borel subgroup contains $`-1`. -/
theorem neg_one_mem : (-1 : GL (Fin 2) R) ∈ GL2Borel R :=
  mem_iff.mpr (by simp)

end GL2Borel

/-- *$`\Gamma_1` in $`\operatorname{GL}_2`*: the invertible matrices {forward_lean}`!![1, b; 0, d]`,
the kernel of the upper-left diagonal coordinate of the Borel subgroup. Under the adjugate right
action $`(P, Q)^T \cdot \begin{pmatrix} a & b \\ c & d \end{pmatrix} = (d P - b Q, -c P + a Q)^T` on
column frames $`(P, Q)^T` of a free module of rank two, it is the stabiliser of the second vector
$`Q`. Over $`\mathbb{Z} / N` its preimage in $`\operatorname{SL}(2, \mathbb{Z})` is the congruence
subgroup $`\Gamma_1(N)`, and it is the level of the points of exact order $`N`. -/
def GL2Gamma1 : Subgroup (GL (Fin 2) R) :=
  ((MonoidHom.fst Rˣ Rˣ).comp (GL2Borel.diag (R := R))).ker.map (GL2Borel R).subtype

namespace GL2Gamma1

variable {R}

@[simp]
theorem mem_iff {g : GL (Fin 2) R} :
    g ∈ GL2Gamma1 R ↔
      (g : Matrix (Fin 2) (Fin 2) R) 0 0 = 1 ∧ (g : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨?_, GL2Borel.apply_one_zero x⟩
    simpa using congrArg Units.val (MonoidHom.mem_ker.mp hx)
  · rintro ⟨h₀, h₁⟩
    exact ⟨⟨g, GL2Borel.mem_iff.mpr h₁⟩, MonoidHom.mem_ker.mpr (Units.ext (by simpa using h₀)),
      rfl⟩

theorem le_GL2Borel : GL2Gamma1 R ≤ GL2Borel R :=
  fun _ hg ↦ GL2Borel.mem_iff.mpr (mem_iff.mp hg).2

/-- Inside the Borel subgroup, $`\Gamma_1` is the kernel of the upper-left diagonal coordinate. -/
theorem subgroupOf_GL2Borel :
    (GL2Gamma1 R).subgroupOf (GL2Borel R) =
      ((MonoidHom.fst Rˣ Rˣ).comp (GL2Borel.diag (R := R))).ker :=
  Subgroup.comap_map_eq_self_of_injective (GL2Borel R).subtype_injective _

/-- *$`[B : \Gamma_1] = \#R^x`*: the upper-left diagonal coordinate maps the Borel subgroup onto the
units, with kernel $`\Gamma_1`. -/
theorem relIndex_GL2Borel : (GL2Gamma1 R).relIndex (GL2Borel R) = Nat.card Rˣ := by
  rw [Subgroup.relIndex, subgroupOf_GL2Borel, Subgroup.index_ker,
    MonoidHom.range_eq_top_of_surjective _ (Prod.fst_surjective.comp GL2Borel.diag_surjective),
    Subgroup.card_top]

/-- The determinant maps $`\Gamma_1` onto the units: {forward_lean}`!![1, 0; 0, u]` has determinant
$`u`. -/
theorem map_det : (GL2Gamma1 R).map Matrix.GeneralLinearGroup.det = ⊤ :=
  eq_top_iff.mpr fun u _ ↦ ⟨GL2Borel.mk 1 u 0, mem_iff.mpr (by simp), by simp⟩

/-- $`-1` lies in $`\Gamma_1` exactly when $`-1 = 1` in {lean}`R`. -/
theorem neg_one_mem_iff : (-1 : GL (Fin 2) R) ∈ GL2Gamma1 R ↔ (-1 : R) = 1 := by
  simp

end GL2Gamma1

variable {R} in
/-- The determinant maps the Borel subgroup onto the units. -/
theorem GL2Borel.map_det : (GL2Borel R).map Matrix.GeneralLinearGroup.det = ⊤ :=
  top_le_iff.mp (GL2Gamma1.map_det.symm.le.trans (Subgroup.map_mono GL2Gamma1.le_GL2Borel))

end CommRing

section FiniteField

variable (F : Type u) [Field F] [Fintype F]

namespace GL2Borel

/-- *The order of the Borel subgroup* of $`\operatorname{GL}_2(\mathbb{F}_q)` is $`q (q - 1)^2`: two
diagonal units and one free upper-right entry. -/
theorem card_eq :
    Nat.card (GL2Borel F) = Fintype.card F * (Fintype.card F - 1) ^ 2 := by
  rw [Nat.card_congr (equivProd (R := F)), Nat.card_prod, Nat.card_prod, Nat.card_units,
    Nat.card_eq_fintype_card]
  ring

/-- *The index of the Borel subgroup* of $`\operatorname{GL}_2(\mathbb{F}_q)` is $`q + 1`, the
number of points of the projective line — hence the dimension of the principal series induced from
$`B`. -/
theorem index_eq : (GL2Borel F).index = Fintype.card F + 1 := by
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hpos : 0 < Fintype.card F * (Fintype.card F - 1) ^ 2 :=
    Nat.mul_pos (by omega) (pow_pos (by omega) 2)
  have hcard := Subgroup.card_mul_index (GL2Borel F)
  rw [card_eq, natCard_GL_fin_two, Nat.card_eq_fintype_card] at hcard
  refine Nat.eq_of_mul_eq_mul_left hpos ?_
  rw [hcard]
  ring

end GL2Borel

end FiniteField

end TauCeti
