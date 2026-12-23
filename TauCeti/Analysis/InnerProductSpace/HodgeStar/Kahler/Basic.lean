/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.ExteriorPower.Basic
public import TauCeti.Analysis.InnerProductSpace.HodgeStar.Isometry
public import TauCeti.Geometry.Symplectic.Complex.InnerProductSpace
-- Private: orthonormal coordinates and the `4 × 4` determinant are used only in proofs.
import TauCeti.Analysis.InnerProductSpace.Orientation
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Sum
import TauCeti.Geometry.Symplectic.Complex.OrthonormalBasis
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.LinearAlgebra.ExteriorPower.Square
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour
import scripts.DocRoles

set_option doc.verso true

/-!
# The Kähler two-vector of an orthogonal complex structure

Let $`V` be a finite-dimensional real inner product space and $`J` an almost complex structure on
$`V` that is orthogonal, $`\langle J v, J w \rangle = \langle v, w \rangle`. Its *Kähler form*
$`\omega(v, w) = \langle J v, w \rangle`, so that $`\langle v, w \rangle = \omega(v, J w)`, is
identified through the inner product with the two-vector
$`\operatorname{kahlerForm}(J) \in \bigwedge^2 V`, characterized by
$`\langle \omega, u \land w \rangle = \langle J u, w \rangle`, and $`\|\omega\|^2 = \dim V / 2`. In
dimension four, in a unitary frame $`e_1, e_2 = J e_1, e_3, e_4 = J e_3`, it is
$`\omega = e_1 \land e_2 + e_3 \land e_4`. The endomorphism $`J` acts on two-forms as a derivation
$`D_J (u \land w) = J u \land w + u \land J w` ({name}`exteriorPower.lieMap` applied to $`2` and
$`J`), which is skew-adjoint and kills $`\omega`.

Conversely, if a two-vector $`F` and an almost complex structure $`J` satisfy
$`\langle u, v \rangle = \langle F, u \land J v \rangle`, then $`J` is the contraction
$`u \mapsto u \lrcorner F` ({name}`TauCeti.twoVectorContraction` of $`F`), so such a $`J` is unique;
it is orthogonal and $`F` is its Kähler two-vector.

In dimension four, for the complex orientation, the one in which unitary frames are positively
oriented, $`\omega` is self-dual, and on the self-dual two-forms
$`\Lambda^+ = \mathbb{R} \omega \oplus (\mathbb{R} \omega)^\perp` the operator $`D_J / 2` is zero on
$`\omega` and squares to $`-1` on its orthogonal complement:
$`D_J^2 \eta = 2 \langle \omega, \eta \rangle \omega - 4 \eta`. This is the complex structure
$`\rho \mapsto \omega_u \times \rho`, $`\omega_u = \omega / \sqrt{2}`, of the anti-$`J`-invariant
self-dual forms. On the anti-self-dual two-forms $`D_J` vanishes, so these are $`J`-invariant.
Finally the self-dual part of $`\xi \land J a - J \xi \land a` is $`\langle \xi, a \rangle \omega`;
this is what makes the principal symbol of the anti-self-dual deformation operator complex linear.

The Hodge-star and self-duality results in dimension four take a positively oriented orthonormal
basis $`e` with $`J e_0 = e_1` and $`J e_2 = e_3` as a witness that the orientation is the complex
one; the conclusions do not depend on the choice of such a frame. Once one witness exists, every
unit vector is the first vector of another
({forward (full := TauCeti.AlmostComplexStructure.exists_orthonormalBasis_apply_zero_eq)}`exists_orthonormalBasis_apply_zero_eq`),
so frame computations at $`e_0` hold at every unit vector.

## Main definitions

* {forward}`TauCeti.AlmostComplexStructure.kahlerForm` $`J`: the Kähler two-vector
  $`\omega \in \bigwedge^2 V`.

## Main results

In the namespace {name}`TauCeti.AlmostComplexStructure`:

* {forward (full := TauCeti.AlmostComplexStructure.sum_ιMulti_apply_eq_two_smul_kahlerForm)}`sum_ιMulti_apply_eq_two_smul_kahlerForm`:
  $`\sum_i b_i \land J b_i = 2 \omega` in every orthonormal basis.
* {forward (full := TauCeti.AlmostComplexStructure.coe_kahlerForm)}`coe_kahlerForm`:
  $`\omega = (1/2) \sum_i b_i \land J b_i` in the exterior algebra, for every orthonormal basis
  $`b`.
* {forward (full := TauCeti.AlmostComplexStructure.commute_kahlerForm)}`commute_kahlerForm`:
  $`\omega` is central in the exterior algebra, $`\omega \land x = x \land \omega`.
* {forward (full := TauCeti.AlmostComplexStructure.inner_apply_left)}`inner_apply_left`: an
  orthogonal $`J` is skew-adjoint.
* {forward (full := TauCeti.AlmostComplexStructure.inner_kahlerForm_ιMulti)}`inner_kahlerForm_ιMulti`:
  $`\langle \omega, u \land w \rangle = \langle J u, w \rangle`, so
  $`\langle \omega, v \land J v \rangle = \|v\|^2`
  ({forward (full := TauCeti.AlmostComplexStructure.inner_kahlerForm_ιMulti_self)}`inner_kahlerForm_ιMulti_self`).
* {forward (full := TauCeti.AlmostComplexStructure.twoVectorContraction_kahlerForm)}`twoVectorContraction_kahlerForm`:
  the contraction by $`\omega` is $`J`, $`v \lrcorner \omega = J v`.
* {forward (full := TauCeti.AlmostComplexStructure.inner_kahlerForm_self)}`inner_kahlerForm_self`:
  $`\langle \omega, \omega \rangle = \dim V / 2`, so $`\|\omega\|^2 = 2` in dimension four
  ({forward (full := TauCeti.AlmostComplexStructure.norm_kahlerForm_sq_eq_two)}`norm_kahlerForm_sq_eq_two`)
  and $`\omega \ne 0` on a nonzero space
  ({forward (full := TauCeti.AlmostComplexStructure.kahlerForm_ne_zero)}`kahlerForm_ne_zero`).
* {forward (full := TauCeti.AlmostComplexStructure.norm_ιMulti_apply_sq)}`norm_ιMulti_apply_sq`:
  $`\|v \land J v\|^2 = \|v\|^4`.
* {forward (full := TauCeti.AlmostComplexStructure.lieMap_kahlerForm)}`lieMap_kahlerForm`:
  $`D_J \omega = 0`.
* {forward (full := TauCeti.AlmostComplexStructure.map_kahlerForm_of_isComplexLinearMap)}`map_kahlerForm_of_isComplexLinearMap`:
  complex-linear isometries preserve $`\omega`.
* {forward (full := TauCeti.AlmostComplexStructure.lieMap_lieMap_lieMap)}`lieMap_lieMap_lieMap`:
  $`D_J^3 = -4 D_J`, so $`\eta + D_J^2 \eta / 4` is $`J`-invariant
  ({forward (full := TauCeti.AlmostComplexStructure.lieMap_add_smul_lieMap_lieMap)}`lieMap_add_smul_lieMap_lieMap`).
* {forward (full := TauCeti.AlmostComplexStructure.inner_lieMap_lieMap_ιMulti)}`inner_lieMap_lieMap_ιMulti`:
  $`\langle D_J^2 \eta, u \land w \rangle = 2 (\eta(J u, J w) - \eta(u, w))`.
* {forward (full := TauCeti.AlmostComplexStructure.norm_lieMap_lieMap_le)}`norm_lieMap_lieMap_le`:
  $`\|D_J^2 \eta\| \le 4 \|\eta\|` for an orthogonal $`J`.
* {forward (full := TauCeti.AlmostComplexStructure.lieMap_eq_zero_iff_forall_inner_ιMulti_apply)}`lieMap_eq_zero_iff_forall_inner_ιMulti_apply`:
  $`D_J \eta = 0` exactly when $`\eta(J u, J w) = \eta(u, w)`.
* {forward (full := TauCeti.AlmostComplexStructure.toLinearMap_eq_twoVectorContraction)}`toLinearMap_eq_twoVectorContraction`:
  a $`J` with $`\langle u, v \rangle = \langle F, u \land J v \rangle` is the contraction by $`F`;
  it is orthogonal
  ({forward (full := TauCeti.AlmostComplexStructure.inner_apply_apply_of_inner_eq)}`inner_apply_apply_of_inner_eq`)
  and $`F` is its Kähler two-vector
  ({forward (full := TauCeti.AlmostComplexStructure.kahlerForm_eq_of_inner_eq)}`kahlerForm_eq_of_inner_eq`).
* {forward (full := TauCeti.AlmostComplexStructure.contractLeft_kahlerForm)}`contractLeft_kahlerForm`:
  $`\iota_u \omega = J u` for an orthogonal $`J`.
* {forward (full := TauCeti.AlmostComplexStructure.repr_apply)}`repr_apply`: the coordinates of
  $`J v` in a unitary frame.
* {forward (full := TauCeti.AlmostComplexStructure.inner_apply_apply_of_orthonormalBasis)}`inner_apply_apply_of_orthonormalBasis`:
  a $`J` with a unitary frame is orthogonal.
* {forward (full := TauCeti.AlmostComplexStructure.kahlerForm_eq_ιMulti_add_ιMulti)}`kahlerForm_eq_ιMulti_add_ιMulti`:
  $`\omega = e_0 \land e_1 + e_2 \land e_3` in a unitary frame.
* {forward (full := TauCeti.AlmostComplexStructure.inner_ιMulti_of_antiinvariant)}`inner_ιMulti_of_antiinvariant`:
  the frame coordinates of an anti-$`J`-invariant two-vector.
* {forward (full := TauCeti.AlmostComplexStructure.hodgeStar_kahlerForm)}`hodgeStar_kahlerForm`:
  $`\star\omega = \omega` for the complex orientation.
* {forward (full := TauCeti.AlmostComplexStructure.inner_kahlerForm_hodgeStar)}`inner_kahlerForm_hodgeStar`:
  $`\langle \omega, \star F \rangle = \langle \omega, F \rangle`.
* {forward (full := TauCeti.AlmostComplexStructure.exists_orthonormalBasis_apply_zero_eq)}`exists_orthonormalBasis_apply_zero_eq`:
  every unit vector starts a positively oriented unitary frame.
* {forward (full := TauCeti.AlmostComplexStructure.inner_kahlerForm_eq_zero_of_hodgeStar_eq_neg)}`inner_kahlerForm_eq_zero_of_hodgeStar_eq_neg`:
  $`\omega` is orthogonal to anti-self-dual forms.
* {forward (full := TauCeti.AlmostComplexStructure.lieMap_lieMap_of_hodgeStar_eq_self)}`lieMap_lieMap_of_hodgeStar_eq_self`:
  $`D_J^2 \eta = 2 \langle \omega, \eta \rangle \omega - 4 \eta` for self-dual $`\eta`.
* {forward (full := TauCeti.AlmostComplexStructure.lieMap_of_hodgeStar_eq_neg)}`lieMap_of_hodgeStar_eq_neg`:
  $`D_J \eta = 0` for anti-self-dual $`\eta`.
* {forward (full := TauCeti.AlmostComplexStructure.ιMulti_sub_ιMulti_add_hodgeStar)}`ιMulti_sub_ιMulti_add_hodgeStar`:
  the self-dual part of $`\xi \land J a - J \xi \land a` is $`\langle \xi, a \rangle \omega`.
* {forward (full := TauCeti.AlmostComplexStructure.hodgeStar_ιMulti_apply)}`hodgeStar_ιMulti_apply`:
  $`\star(x \land J x) = \|x\|^2 \omega - x \land J x` for the complex orientation.
* {forward (full := TauCeti.AlmostComplexStructure.eq_smul_kahlerForm_add_of_lieMap_eq_zero)}`eq_smul_kahlerForm_add_of_lieMap_eq_zero`:
  a $`J`-invariant $`\eta` is $`(\langle \omega, \eta \rangle / 2) \omega + (\eta - \star\eta) / 2`;
  conversely, $`D_J \eta = 0` when $`\eta + \star\eta` is a multiple of $`\omega`
  ({forward (full := TauCeti.AlmostComplexStructure.lieMap_eq_zero_of_add_hodgeStar_eq_smul)}`lieMap_eq_zero_of_add_hodgeStar_eq_smul`).

The supporting norm-preservation and four-frame construction lemmas live in
{module}`TauCeti.Geometry.Symplectic.Complex.InnerProductSpace` and
{module}`TauCeti.Geometry.Symplectic.Complex.OrthonormalBasis`, respectively.

## References

* S. K. Donaldson and P. B. Kronheimer, _The Geometry of Four-Manifolds_, Oxford (1990).
* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, Section 2.1.
-/

public section

noncomputable section

open Module exteriorPower
open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

namespace TauCeti.AlmostComplexStructure

/-- The *Kähler form* of an almost complex structure {lean}`J` on a real inner product space, as a
two-vector: $`\omega = (1 / 2) \sum_i b_i \land J b_i` for an orthonormal basis $`b`. It does not
depend on the orthonormal basis ({forward}`sum_ιMulti_apply_eq_two_smul_kahlerForm`,
{forward}`coe_kahlerForm`), and when {lean}`J` is orthogonal it represents the two-form
$`\omega(u, w) = \langle J u, w \rangle` ({forward}`inner_kahlerForm_ιMulti`). -/
def kahlerForm (J : AlmostComplexStructure V) : ⋀[ℝ]^2 V :=
  (2⁻¹ : ℝ) • ∑ i, ιMulti ℝ 2 ![stdOrthonormalBasis ℝ V i, J (stdOrthonormalBasis ℝ V i)]

/-- The Kähler two-vector is half the sum of $`b_i \land J b_i` in the standard orthonormal basis.
-/
theorem kahlerForm_def (J : AlmostComplexStructure V) :
    J.kahlerForm = (2⁻¹ : ℝ) • ∑ i,
      ιMulti ℝ 2 ![stdOrthonormalBasis ℝ V i, J (stdOrthonormalBasis ℝ V i)] := (rfl)

/-- *The Kähler two-vector in any orthonormal basis*: $`\sum_i b_i \land J b_i = 2 \omega`, as in
the definition of $`\omega` through the standard orthonormal basis. -/
theorem sum_ιMulti_apply_eq_two_smul_kahlerForm (J : AlmostComplexStructure V) {ι : Type*}
    [Fintype ι] (b : OrthonormalBasis ι ℝ V) :
    ∑ i, ιMulti ℝ 2 ![b i, J (b i)] = (2 : ℝ) • J.kahlerForm := by
  set c := stdOrthonormalBasis ℝ V
  -- Expand each `c j` inside `J` in the basis `b`, and then each `b i` outside `J` in `c`.
  have h : ∑ j, ExteriorAlgebra.ι ℝ (c j) * ExteriorAlgebra.ι ℝ (J (c j)) =
      ∑ i, ExteriorAlgebra.ι ℝ (b i) * ExteriorAlgebra.ι ℝ (J (b i)) := by
    calc _ = ∑ j, ∑ i, ⟪b i, c j⟫ •
          (ExteriorAlgebra.ι ℝ (c j) * ExteriorAlgebra.ι ℝ (J (b i))) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simpa [Finset.mul_sum, mul_smul_comm] using congrArg
            (fun v ↦ ExteriorAlgebra.ι ℝ (c j) * ExteriorAlgebra.ι ℝ (J v)) (b.sum_repr' (c j)).symm
      _ = _ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simpa [Finset.sum_mul, smul_mul_assoc, real_inner_comm] using congrArg
            (fun v ↦ ExteriorAlgebra.ι ℝ v * ExteriorAlgebra.ι ℝ (J (b i))) (c.sum_repr' (b i))
  ext
  simp [kahlerForm_def, ExteriorAlgebra.ιMulti_apply, c, h]

/-- The Kähler two-vector in the exterior algebra is $`\omega = (1/2) \sum_i b_i \land J b_i` for
every orthonormal basis {lean}`b`. -/
theorem coe_kahlerForm (J : AlmostComplexStructure V) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ V) :
    (J.kahlerForm : ExteriorAlgebra ℝ V) =
      (2⁻¹ : ℝ) • ∑ i, ExteriorAlgebra.ι ℝ (b i) * ExteriorAlgebra.ι ℝ (J (b i)) := by
  have h := congrArg (fun x : ⋀[ℝ]^2 V ↦ (2⁻¹ : ℝ) • (x : ExteriorAlgebra ℝ V))
    (J.sum_ιMulti_apply_eq_two_smul_kahlerForm b)
  simpa [ExteriorAlgebra.ιMulti_apply, smul_smul] using h.symm

/-- *The Kähler two-vector is central in the exterior algebra*: being of even degree, $`\omega`
commutes with every multivector, $`\omega \land x = x \land \omega`. -/
theorem commute_kahlerForm (J : AlmostComplexStructure V) (x : ExteriorAlgebra ℝ V) :
    Commute (J.kahlerForm : ExteriorAlgebra ℝ V) x :=
  Subalgebra.mem_center_iff.1 (TauCeti.ExteriorAlgebra.mem_center_of_mem_of_even
    J.kahlerForm.property even_two) x |>.symm

/-! ### The derivation action of $`J` on two-vectors -/

/-- $`D_J^2 (u \land w) = 2 (J u \land J w) - 2 (u \land w)`. -/
theorem lieMap_lieMap_ιMulti (J : AlmostComplexStructure V) (u w : V) :
    lieMap 2 J.toLinearMap (lieMap 2 J.toLinearMap (ιMulti ℝ 2 ![u, w])) =
      (2 : ℝ) • ιMulti ℝ 2 ![J u, J w] - (2 : ℝ) • ιMulti ℝ 2 ![u, w] := by
  refine ext_inner_ιMulti_two fun a b ↦ ?_
  simp only [lieMap_two_apply_ιMulti, map_add, inner_add_left, inner_sub_left,
    real_inner_smul_left, inner_ιMulti_two, apply_apply, inner_neg_left]
  ring

/-- *$`D_J^3 = -4 D_J` on two-vectors.* Hence $`D_J^2 / 4` is minus the projection onto the
anti-{lean}`J`-invariant two-vectors, the $`-4`-eigenspace of $`D_J^2`, and $`\eta + D_J^2 \eta / 4`
is the {lean}`J`-invariant part of {lean}`η`. -/
theorem lieMap_lieMap_lieMap (J : AlmostComplexStructure V) (η : ⋀[ℝ]^2 V) :
    lieMap 2 J.toLinearMap (lieMap 2 J.toLinearMap (lieMap 2 J.toLinearMap η)) =
      -(4 : ℝ) • lieMap 2 J.toLinearMap η := by
  set D := lieMap 2 J.toLinearMap
  have key : D ∘ₗ D ∘ₗ D = -(4 : ℝ) • D := by
    refine linearMap_ext_inner_ιMulti_two fun a b u w ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, D]
    rw [lieMap_lieMap_ιMulti]
    simp only [map_sub, map_smul, lieMap_two_apply_ιMulti, inner_add_left, inner_sub_left,
      real_inner_smul_left, inner_ιMulti_two, apply_apply, inner_neg_left]
    ring
  exact LinearMap.congr_fun key η

/-- The two-form $`\eta + D_J^2 \eta / 4` is {lean}`J`-invariant. -/
theorem lieMap_add_smul_lieMap_lieMap (J : AlmostComplexStructure V) (η : ⋀[ℝ]^2 V) :
    lieMap 2 J.toLinearMap
        (η + (4⁻¹ : ℝ) • lieMap 2 J.toLinearMap (lieMap 2 J.toLinearMap η)) = 0 := by
  rw [map_add, map_smul, lieMap_lieMap_lieMap, smul_smul]
  norm_num

section Orthogonal

variable {J : AlmostComplexStructure V} (hJ : ∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫)
include hJ

omit [FiniteDimensional ℝ V] in
/-- An orthogonal almost complex structure is skew-adjoint, {lean}`⟪J v, w⟫ = -⟪v, J w⟫`. -/
theorem inner_apply_left (v w : V) : ⟪J v, w⟫ = -⟪v, J w⟫ :=
  J.bilinForm_apply_left_eq_neg_apply_right (g := innerₗ V) hJ v w

/-- In any orthonormal basis {lean}`b`,
$`\langle \sum_i b_i \land J b_i, u \land w \rangle = 2 \langle J u, w \rangle`. -/
private theorem inner_sum_ιMulti_apply {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)
    (u w : V) : ⟪∑ i, ιMulti ℝ 2 ![b i, J (b i)], ιMulti ℝ 2 ![u, w]⟫ = 2 * ⟪J u, w⟫ := by
  -- Expanding in the orthonormal basis `b`, each sum is `±⟪J u, w⟫`.
  have hsum (x y : V) : ∑ i, ⟪b i, x⟫ * ⟪J (b i), y⟫ = ⟪J x, y⟫ := by
    rw [inner_apply_left hJ x, ← b.sum_inner_mul_inner x (J y), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_apply_left hJ, real_inner_comm x]
    ring
  simp only [sum_inner, inner_ιMulti_two, Finset.sum_sub_distrib, hsum]
  rw [inner_apply_left hJ w u, real_inner_comm w (J u)]
  ring

/-- *The Kähler two-vector represents the Kähler form*:
$`\langle \omega, u \land w \rangle = \langle J u, w \rangle`. -/
@[simp]
theorem inner_kahlerForm_ιMulti (u w : V) :
    ⟪J.kahlerForm, ιMulti ℝ 2 ![u, w]⟫ = ⟪J u, w⟫ := by
  rw [kahlerForm, real_inner_smul_left, inner_sum_ιMulti_apply hJ]
  ring

/-- *The Kähler two-vector tames an orthogonal almost complex structure* with constant $`1`:
$`\langle \omega, v \land J v \rangle = \|v\|^2`. -/
theorem inner_kahlerForm_ιMulti_self (v : V) :
    ⟪J.kahlerForm, ιMulti ℝ 2 ![v, J v]⟫ = ‖v‖ ^ 2 := by
  rw [inner_kahlerForm_ιMulti hJ, hJ, real_inner_self_eq_norm_sq]

/-- *The contraction by the Kähler two-vector is {lean}`J`*: $`v \lrcorner \omega = J v`. -/
@[simp]
theorem twoVectorContraction_kahlerForm (v : V) : twoVectorContraction J.kahlerForm v = J v :=
  ext_inner_right ℝ fun w ↦ by rw [inner_twoVectorContraction_apply, inner_kahlerForm_ιMulti hJ]

/-- $`\langle \omega, \omega \rangle = \dim V / 2`: in a unitary frame
$`\omega = e_1 \land e_2 + e_3 \land e_4 + \cdots` is a sum of $`\dim V / 2` orthonormal
two-vectors. -/
theorem inner_kahlerForm_self : ⟪J.kahlerForm, J.kahlerForm⟫ = finrank ℝ V / 2 := by
  nth_rewrite 2 [kahlerForm]
  simp [inner_sum, real_inner_smul_right, inner_kahlerForm_ιMulti hJ, norm_apply hJ,
    div_eq_inv_mul]

/-- $`\|\omega\|^2 = \dim V / 2`, the simp normal form of {name}`inner_kahlerForm_self`. -/
@[simp]
theorem norm_kahlerForm_sq : ‖J.kahlerForm‖ ^ 2 = finrank ℝ V / 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_kahlerForm_self hJ]

/-- $`\|\omega\|^2 = 2` in dimension four. -/
theorem norm_kahlerForm_sq_eq_two [Fact (finrank ℝ V = 4)] : ‖J.kahlerForm‖ ^ 2 = 2 := by
  rw [norm_kahlerForm_sq hJ, Fact.out (p := finrank ℝ V = 4)]
  norm_num

/-- The Kähler two-vector of an orthogonal {lean}`J` on a nonzero space is nonzero, since
$`\|\omega\|^2 = \dim V / 2`. -/
theorem kahlerForm_ne_zero [Nontrivial V] : J.kahlerForm ≠ 0 := by
  rw [← norm_ne_zero_iff, ← pow_ne_zero_iff two_ne_zero, norm_kahlerForm_sq hJ]
  exact div_ne_zero (Nat.cast_ne_zero.2 Module.finrank_pos.ne') two_ne_zero

/-- $`\|v \land J v\|^2 = \|v\|^4` for an orthogonal {lean}`J`, since {lean}`J v` is orthogonal to
{lean}`v` and has the same norm. -/
theorem norm_ιMulti_apply_sq (v : V) : ‖ιMulti ℝ 2 ![v, J v]‖ ^ 2 = ‖v‖ ^ 4 := by
  rw [← real_inner_self_eq_norm_sq, inner_ιMulti_two, hJ, real_inner_comm, inner_apply_self hJ,
    real_inner_self_eq_norm_sq]
  ring

/-- A complex-linear linear isometry equivalence between orthogonal almost complex inner product
spaces transports the Kähler two-vector. -/
theorem map_kahlerForm_of_isComplexLinearMap {V' : Type*} [NormedAddCommGroup V']
    [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V'] {J' : AlmostComplexStructure V'}
    {f : V ≃ₗᵢ[ℝ] V'} (hfJ : IsComplexLinearMap J J' f.toLinearMap) :
    exteriorPower.map 2 f.toLinearMap J.kahlerForm = J'.kahlerForm := by
  have hfJ' : ∀ v, f (J v) = J' (f v) := (isComplexLinearMap_iff_apply J J' f.toLinearMap).1 hfJ
  have hJ' : ∀ u w, ⟪J' u, J' w⟫ = ⟪u, w⟫ := fun u w ↦ by
    obtain ⟨u, rfl⟩ := f.surjective u
    obtain ⟨w, rfl⟩ := f.surjective w
    rw [← hfJ', ← hfJ', f.inner_map_map, f.inner_map_map, hJ]
  refine ext_inner_ιMulti_two fun u' w' ↦ ?_
  obtain ⟨u, rfl⟩ := f.surjective u'
  obtain ⟨w, rfl⟩ := f.surjective w'
  have hmap : exteriorPower.map 2 f.toLinearMap (ιMulti ℝ 2 ![u, w]) = ιMulti ℝ 2 ![f u, f w] :=
    exteriorPower.map_apply_ιMulti_two f.toLinearMap u w
  rw [← hmap]
  refine (exteriorPower.inner_map_map f.toLinearIsometry J.kahlerForm
    (ιMulti ℝ 2 ![u, w])).trans ?_
  rw [inner_kahlerForm_ιMulti hJ, hmap, inner_kahlerForm_ιMulti hJ', ← hfJ', f.inner_map_map]

/-- $`D_J^2 \eta` (minus four times the anti-{lean}`J`-invariant part of {lean}`η`), read on pairs
of vectors: $`\langle D_J^2 \eta, u \land w \rangle = 2 (\eta(J u, J w) - \eta(u, w))` for an
orthogonal {lean}`J`. -/
theorem inner_lieMap_lieMap_ιMulti (η : ⋀[ℝ]^2 V) (u w : V) :
    ⟪lieMap 2 J.toLinearMap (lieMap 2 J.toLinearMap η), ιMulti ℝ 2 ![u, w]⟫ =
      2 * (⟪η, ιMulti ℝ 2 ![J u, J w]⟫ - ⟪η, ιMulti ℝ 2 ![u, w]⟫) := by
  rw [inner_lieMap_left (inner_apply_left hJ), inner_lieMap_left (inner_apply_left hJ), neg_neg,
    lieMap_lieMap_ιMulti, inner_sub_right, real_inner_smul_right, real_inner_smul_right]
  ring

/-- *$`D_J^2 / 4` has norm at most one*: $`\|D_J^2 \eta\| \le 4 \|\eta\|` for an orthogonal
{lean}`J`, so the anti-{lean}`J`-invariant part $`-D_J^2 \eta / 4` of {lean}`η` is no longer than
{lean}`η`. Since $`D_J` is skew-adjoint and $`D_J^3 = -4 D_J`, $`\|D_J^2 \eta\| = 2 \|D_J \eta\|`
and $`\|D_J \eta\|^2 = -\langle \eta, D_J^2 \eta \rangle \le 2 \|\eta\| \|D_J \eta\|`. -/
theorem norm_lieMap_lieMap_le (η : ⋀[ℝ]^2 V) :
    ‖lieMap 2 J.toLinearMap (lieMap 2 J.toLinearMap η)‖ ≤ 4 * ‖η‖ := by
  set D := lieMap 2 J.toLinearMap
  have hskew (x y : ⋀[ℝ]^2 V) : ⟪D x, y⟫ = -⟪x, D y⟫ := inner_lieMap_left (inner_apply_left hJ) x y
  -- `‖D² η‖² = 4 ‖D η‖²`.
  have h₂ : ‖D (D η)‖ ^ 2 = 4 * ‖D η‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hskew,
      lieMap_lieMap_lieMap, inner_smul_right]
    ring
  -- `‖D η‖² ≤ ‖η‖ ‖D² η‖`.
  have h₁ : ‖D η‖ ^ 2 ≤ ‖η‖ * ‖D (D η)‖ := by
    rw [← real_inner_self_eq_norm_sq, hskew]
    exact (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
  have h₂' : ‖D (D η)‖ = 2 * ‖D η‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 (by rw [h₂]; ring)
  rw [h₂'] at h₁ ⊢
  nlinarith [norm_nonneg (D η), norm_nonneg η]

/-- *The {lean}`J`-invariant two-forms are the kernel of $`D_J`*: for an orthogonal {lean}`J`,
$`D_J \eta = 0` exactly when $`\eta(J u, J w) = \eta(u, w)` for all $`u` and $`w`, where
$`\eta(u, w) = \langle \eta, u \land w \rangle`. -/
theorem lieMap_eq_zero_iff_forall_inner_ιMulti_apply (η : ⋀[ℝ]^2 V) :
    lieMap 2 J.toLinearMap η = 0 ↔
      ∀ u w, ⟪η, ιMulti ℝ 2 ![J u, J w]⟫ = ⟪η, ιMulti ℝ 2 ![u, w]⟫ := by
  set D := lieMap 2 J.toLinearMap
  refine ⟨fun h u w ↦ ?_, fun h ↦ ?_⟩
  · have h2 := inner_lieMap_lieMap_ιMulti hJ η u w
    rw [h, map_zero, inner_zero_left] at h2
    linarith
  · -- `D_J² η = 0` on every wedge, and `‖D_J η‖² = -⟪η, D_J² η⟫` since `D_J` is skew-adjoint.
    have h2 : D (D η) = 0 := ext_inner_ιMulti_two fun u w ↦ by
      rw [inner_lieMap_lieMap_ιMulti hJ, h, sub_self, mul_zero, inner_zero_left]
    have h1 : ‖D η‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, inner_lieMap_left (inner_apply_left hJ), h2,
        inner_zero_right, neg_zero]
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1)

end Orthogonal

/-- The derivation action of {lean}`J` kills each complex line $`v \land J v`:
$`D_J (v \land J v) = J v \land J v + v \land J (J v) = J v \land J v - v \land v = 0`. No
orthogonality of {lean}`J` is needed, nor any inner product on the underlying real module. -/
theorem lieMap_ιMulti_apply {W : Type*} [AddCommGroup W] [Module ℝ W]
    (J : AlmostComplexStructure W) (v : W) :
    exteriorPower.lieMap 2 J.toLinearMap (ιMulti ℝ 2 ![v, J v]) = 0 := by
  have h : ∀ x : W, ιMulti ℝ 2 ![x, x] = 0 := fun x ↦
    (ιMulti ℝ 2).map_eq_zero_of_eq _ (i := 0) (j := 1) (by simp) (by decide)
  have h' : ∀ x : W, ιMulti ℝ 2 ![x, -x] = 0 := fun x ↦ by
    rw [← neg_one_smul ℝ x, ιMulti_two_smul_right, h, smul_zero]
  rw [lieMap_two_apply_ιMulti]
  simp [AlmostComplexStructure.apply_apply, h, h']

/-- The derivation action of {lean}`J` on two-forms kills the Kähler form: $`D_J \omega = 0`. Each
summand $`b \land J b` is killed by {name}`lieMap_ιMulti_apply`; no orthogonality of {lean}`J` is
needed. -/
@[simp]
theorem lieMap_kahlerForm (J : AlmostComplexStructure V) :
    exteriorPower.lieMap 2 J.toLinearMap J.kahlerForm = 0 := by
  simp only [kahlerForm_def, map_smul, map_sum, lieMap_ιMulti_apply, Finset.sum_const_zero,
    smul_zero]

/-! ### Almost complex structures represented by a two-vector -/

section Contraction

variable {F : ⋀[ℝ]^2 V} {J : AlmostComplexStructure V}
  (hJ : ∀ u v, ⟪u, v⟫ = ⟪F, ιMulti ℝ 2 ![u, J v]⟫)
include hJ

/-- *Uniqueness of the compatible complex structure.* An almost complex structure {lean}`J` with
$`g(u, v) = \omega(u, J v)`, where $`\omega(u, w) = \langle F, u \land w \rangle`, is the
contraction by {lean}`F`. -/
theorem toLinearMap_eq_twoVectorContraction : J.toLinearMap = twoVectorContraction F := by
  -- Taking `v = -J w` gives `⟪u ⌟ F, w⟫ = -⟪u, J w⟫`.
  have hA (u w : V) : ⟪twoVectorContraction F u, w⟫ = -⟪u, J w⟫ := by
    have h := hJ u (-J w)
    rw [map_neg, J.apply_apply, neg_neg, inner_neg_right] at h
    rw [inner_twoVectorContraction_apply, ← h]
  refine LinearMap.ext fun u ↦ ext_inner_right ℝ fun w ↦ ?_
  rw [inner_twoVectorContraction_apply_left, real_inner_comm (twoVectorContraction F w) u, hA,
    neg_neg, real_inner_comm]

/-- An almost complex structure with $`g(u, v) = \omega(u, J v)` is orthogonal. -/
theorem inner_apply_apply_of_inner_eq (u v : V) : ⟪J u, J v⟫ = ⟪u, v⟫ := by
  have h : J u = twoVectorContraction F u :=
    LinearMap.congr_fun (toLinearMap_eq_twoVectorContraction hJ) u
  rw [h, inner_twoVectorContraction_apply, hJ]

/-- A two-vector {lean}`F` with $`g(u, v) = \omega(u, J v)` is the Kähler two-vector of {lean}`J`.
-/
theorem kahlerForm_eq_of_inner_eq : J.kahlerForm = F := by
  refine ext_inner_ιMulti_two fun u w ↦ ?_
  have h : J u = twoVectorContraction F u :=
    LinearMap.congr_fun (toLinearMap_eq_twoVectorContraction hJ) u
  rw [inner_kahlerForm_ιMulti (inner_apply_apply_of_inner_eq hJ), h,
    inner_twoVectorContraction_apply]

end Contraction

/-- *Contracting the Kähler two-vector* by $`\langle u, \cdot \rangle` gives {lean}`J u`, for an
orthogonal {lean}`J`: $`\iota_u \omega = J u` in the exterior algebra. -/
theorem contractLeft_kahlerForm {J : AlmostComplexStructure V}
    (hJ : ∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫) (u : V) :
    CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℝ V)) (innerₗ V u)
        (J.kahlerForm : ExteriorAlgebra ℝ V) =
      ExteriorAlgebra.ι ℝ (J u) := by
  rw [← twoVectorContraction_kahlerForm hJ u, twoVectorContraction_apply,
    ExteriorAlgebra.ι_ιInv_of_mem_exteriorPower_one
      (ExteriorAlgebra.contractLeft_mem_exteriorPower _ (n := 1) J.kahlerForm.property)]

/-! ### Dimension four -/

section Frame

variable {e : OrthonormalBasis (Fin 4) ℝ V} {J : AlmostComplexStructure V}

variable (h₀ : J (e 0) = e 1) (h₂ : J (e 2) = e 3)

omit [FiniteDimensional ℝ V] in
include h₀ h₂ in
/-- The coordinates of {lean}`J v` in a unitary frame: {lean}`J` rotates each of the planes
$`\langle e_0, e_1\rangle` and $`\langle e_2, e_3\rangle` by a right angle. -/
theorem repr_apply (v : V) (i : Fin 4) :
    e.repr (J v) i = ![-e.repr v 1, e.repr v 0, -e.repr v 3, e.repr v 2] i := by
  have h₁ : J (e 1) = -e 0 := by rw [← h₀, J.apply_apply]
  have h₃ : J (e 3) = -e 2 := by rw [← h₂, J.apply_apply]
  have hv : J v = ∑ i, e.repr v i • J (e i) := by
    conv_lhs => rw [← e.sum_repr v]
    simp [map_sum, map_smul]
  rw [hv, Fin.sum_univ_four, h₀, h₁, h₂, h₃]
  fin_cases i <;> simp [OrthonormalBasis.repr_self]

omit [FiniteDimensional ℝ V] in
include h₀ h₂ in
/-- An almost complex structure with a unitary frame, $`J e_0 = e_1` and $`J e_2 = e_3` for an
orthonormal basis {lean}`e`, is orthogonal. -/
theorem inner_apply_apply_of_orthonormalBasis (v w : V) : ⟪J v, J w⟫ = ⟪v, w⟫ := by
  simp only [e.inner_eq_sum_repr, conj_trivial, Fin.sum_univ_four, repr_apply h₀ h₂,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  ring

include h₀ h₂ in
/-- In a unitary frame the Kähler two-vector is $`\omega = e_0 \land e_1 + e_2 \land e_3`. -/
theorem kahlerForm_eq_ιMulti_add_ιMulti :
    J.kahlerForm = ιMulti ℝ 2 ![e 0, e 1] + ιMulti ℝ 2 ![e 2, e 3] := by
  refine ext_inner_ιMulti_two fun u w ↦ ?_
  rw [inner_kahlerForm_ιMulti (inner_apply_apply_of_orthonormalBasis h₀ h₂), inner_add_left,
    inner_ιMulti_two, inner_ιMulti_two]
  simp only [← e.repr_apply_apply, e.inner_eq_sum_repr (J _), conj_trivial, Fin.sum_univ_four,
    repr_apply h₀ h₂, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  ring

include h₀ h₂ in
/-- *The frame coordinates of an anti-{lean}`J`-invariant two-vector.* If
$`\langle x, J a \land J b \rangle = -\langle x, a \land b \rangle` for all $`a`, $`b`, then in a
unitary frame, with $`x_{ij} = \langle x, e_i \land e_j \rangle`, $`x_{01} = x_{23} = 0`,
$`x_{13} = -x_{02}` and $`x_{12} = x_{03}`. -/
theorem inner_ιMulti_of_antiinvariant {x : ⋀[ℝ]^2 V}
    (hx : ∀ a b, ⟪x, ιMulti ℝ 2 ![J a, J b]⟫ = -⟪x, ιMulti ℝ 2 ![a, b]⟫) :
    ⟪x, ιMulti ℝ 2 ![e 0, e 1]⟫ = 0 ∧ ⟪x, ιMulti ℝ 2 ![e 2, e 3]⟫ = 0 ∧
      ⟪x, ιMulti ℝ 2 ![e 1, e 3]⟫ = -⟪x, ιMulti ℝ 2 ![e 0, e 2]⟫ ∧
      ⟪x, ιMulti ℝ 2 ![e 1, e 2]⟫ = ⟪x, ιMulti ℝ 2 ![e 0, e 3]⟫ := by
  have h₁ : J (e 1) = -e 0 := by rw [← h₀, J.apply_apply]
  have h₃ : J (e 3) = -e 2 := by rw [← h₂, J.apply_apply]
  have h01 := hx (e 0) (e 1)
  have h23 := hx (e 2) (e 3)
  have h02 := hx (e 0) (e 2)
  have h03 := hx (e 0) (e 3)
  rw [h₀, h₁, ιMulti_two_neg_right, ιMulti_two_swap, neg_neg] at h01
  rw [h₂, h₃, ιMulti_two_neg_right, ιMulti_two_swap, neg_neg] at h23
  rw [h₀, h₂] at h02
  rw [h₀, h₃, ιMulti_two_neg_right, inner_neg_right] at h03
  refine ⟨by linarith, by linarith, h02, by linarith⟩

variable [Fact (finrank ℝ V = 4)] {o : Orientation ℝ V (Fin 4)} (hkl : 2 + 2 = finrank ℝ V)
  (he : e.toBasis.orientation = o)

include he h₀ h₂ in
/-- *The Kähler two-vector is self-dual* for the complex orientation, $`\star\omega = \omega`: in a
positively oriented unitary frame, $`\star(e_0 \land e_1) = e_2 \land e_3`. -/
theorem hodgeStar_kahlerForm : o.hodgeStar hkl J.kahlerForm = J.kahlerForm := by
  refine ext_inner_ιMulti_two fun u w ↦ ?_
  rw [kahlerForm_eq_ιMulti_add_ιMulti h₀ h₂, map_add, inner_add_left, inner_add_left,
    o.inner_hodgeStar_ιMulti_two hkl, o.inner_hodgeStar_ιMulti_two hkl, inner_ιMulti_two,
    inner_ιMulti_two]
  simp [o.volumeForm_robust e he, Basis.det_apply, Matrix.det_fin_four, Basis.toMatrix_apply,
    ← e.repr_apply_apply, OrthonormalBasis.repr_self]
  ring

omit [FiniteDimensional ℝ V] in
include he h₀ h₂ in
/-- *Unitary frames through a unit vector.* If {lean}`J` has a positively oriented unitary frame,
$`J e_0 = e_1` and $`J e_2 = e_3`, then every unit vector {lean}`ξ` is the first vector of another:
there is a positively oriented orthonormal basis $`e'` with $`e'_0 = \xi`, $`J e'_0 = e'_1` and
$`J e'_2 = e'_3`. -/
theorem exists_orthonormalBasis_apply_zero_eq {ξ : V} (hξ : ‖ξ‖ = 1) :
    ∃ e' : OrthonormalBasis (Fin 4) ℝ V, e'.toBasis.orientation = o ∧ e' 0 = ξ ∧
      J (e' 0) = e' 1 ∧ J (e' 2) = e' 3 := by
  have hJ := inner_apply_apply_of_orthonormalBasis h₀ h₂
  obtain ⟨e', he'₀, h₀', h₂'⟩ := exists_unitary_orthonormalBasis_of_norm_eq_one hJ hξ
  refine ⟨e', ?_, he'₀, h₀', h₂'⟩
  rw [toBasis_orientation_eq_symplecticForm_orientation_four (J.symplecticForm_apply hJ) h₀' h₂',
    ← toBasis_orientation_eq_symplecticForm_orientation_four (J.symplecticForm_apply hJ) h₀ h₂, he]

include he h₀ h₂ in
/-- *The Hodge star preserves the $`\omega`-component* of a two-form,
$`\langle \omega, \star F \rangle = \langle \omega, F \rangle`, since $`\omega` is self-dual for the
complex orientation. -/
theorem inner_kahlerForm_hodgeStar (F : ⋀[ℝ]^2 V) :
    ⟪J.kahlerForm, o.hodgeStar hkl F⟫ = ⟪J.kahlerForm, F⟫ :=
  o.inner_hodgeStar_right_of_hodgeStar_eq_self even_two hkl (hodgeStar_kahlerForm h₀ h₂ hkl he) F

include he h₀ h₂ in
/-- *The Kähler form is orthogonal to the anti-self-dual forms*: $`\langle \omega, \mu \rangle = 0`
when $`\star\mu = -\mu`, since $`\omega` is self-dual for the complex orientation. -/
theorem inner_kahlerForm_eq_zero_of_hodgeStar_eq_neg {μ : ⋀[ℝ]^2 V}
    (hμ : o.hodgeStar hkl μ = -μ) : ⟪J.kahlerForm, μ⟫ = 0 := by
  have h := o.inner_hodgeStar_right_of_hodgeStar_eq_neg even_two hkl hμ J.kahlerForm
  rw [hodgeStar_kahlerForm h₀ h₂ hkl he, real_inner_comm] at h
  linarith

include he h₀ h₂ in
/-- The square of the derivation action of {lean}`J` on the self-dual part of a two-form:
$`D_J^2 (x + \star x) = 4 \langle \omega, x \rangle \omega - 4 (x + \star x)`. -/
private theorem lieMap_lieMap_add_hodgeStar
    (x : ⋀[ℝ]^2 V) :
    exteriorPower.lieMap 2 J.toLinearMap (exteriorPower.lieMap 2 J.toLinearMap
      (x + o.hodgeStar hkl x)) =
      (4 * ⟪J.kahlerForm, x⟫) • J.kahlerForm - (4 : ℝ) • (x + o.hodgeStar hkl x) := by
  have hJ := inner_apply_apply_of_orthonormalBasis h₀ h₂
  set D := exteriorPower.lieMap 2 J.toLinearMap
  -- Move both derivations to the right, where they act on the wedge `u ∧ w`.
  have hD (z y : ⋀[ℝ]^2 V) : ⟪D (D z), y⟫ = ⟪z, D (D y)⟫ := by
    rw [inner_lieMap_left (inner_apply_left hJ),
      inner_lieMap_left (inner_apply_left hJ), neg_neg]
  have key : D ∘ₗ D ∘ₗ (LinearMap.id + (o.hodgeStar hkl).toLinearMap) =
      (4 : ℝ) • (innerₗ _ J.kahlerForm).smulRight J.kahlerForm -
        (4 : ℝ) • (LinearMap.id + (o.hodgeStar hkl).toLinearMap) := by
    refine linearMap_ext_inner_ιMulti_two fun a b u w ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.add_apply, LinearMap.id_apply, LinearEquiv.coe_toLinearMap,
          LinearMap.smulRight_apply,
      innerₗ_apply_apply, hD, D, exteriorPower.lieMap_two_apply_ιMulti, map_add,
      J.apply_apply, inner_add_left, inner_add_right, inner_sub_left, real_inner_smul_left,
      inner_kahlerForm_ιMulti hJ, o.inner_hodgeStar_ιMulti_two hkl, inner_ιMulti_two,
      o.volumeForm_robust e he, Basis.det_apply, Matrix.det_fin_four]
    simp only [e.inner_eq_sum_repr, conj_trivial, Fin.sum_univ_four, Basis.toMatrix_apply,
      OrthonormalBasis.coe_toBasis_repr_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, map_neg,
      _root_.neg_apply, PiLp.neg_apply, repr_apply h₀ h₂]
    ring
  simpa only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.add_apply, LinearMap.id_apply, LinearEquiv.coe_toLinearMap, LinearMap.smulRight_apply,
    innerₗ_apply_apply, smul_smul] using LinearMap.congr_fun key x

include he h₀ h₂ in
/-- *{lean}`J` acts on the self-dual two-forms as a rotation about $`\omega`*: for self-dual
{lean}`η`, $`D_J^2 \eta = 2 \langle \omega, \eta \rangle \omega - 4 \eta`. Since
$`\langle \omega, \omega \rangle = 2`, the map $`D_J / 2` is zero on $`\omega` and squares to $`-1`
on the orthogonal complement of $`\omega` in $`\Lambda^+`. -/
theorem lieMap_lieMap_of_hodgeStar_eq_self
    {η : ⋀[ℝ]^2 V} (hη : o.hodgeStar hkl η = η) :
    exteriorPower.lieMap 2 J.toLinearMap (exteriorPower.lieMap 2 J.toLinearMap η) =
      (2 * ⟪J.kahlerForm, η⟫) • J.kahlerForm - (4 : ℝ) • η := by
  have h := lieMap_lieMap_add_hodgeStar h₀ h₂ hkl he η
  rw [hη, map_add, map_add] at h
  linear_combination (norm := module) (2⁻¹ : ℝ) • h

include he h₀ h₂ in
/-- *{lean}`J` acts trivially on the anti-self-dual two-forms*: $`D_J \eta = 0` for
$`\star\eta = -\eta`. Since $`D_J` is skew-adjoint, this says that an anti-self-dual two-form is
{lean}`J`-invariant, $`\eta(J u, J w) = \eta(u, w)`, as is $`\omega`; the anti-self-dual forms are
the primitive $`(1,1)`-forms. -/
theorem lieMap_of_hodgeStar_eq_neg {η : ⋀[ℝ]^2 V} (hη : o.hodgeStar hkl η = -η) :
    exteriorPower.lieMap 2 J.toLinearMap η = 0 := by
  have hJ := inner_apply_apply_of_orthonormalBasis h₀ h₂
  set D := exteriorPower.lieMap 2 J.toLinearMap
  -- `D_J` kills the anti-self-dual part `x - ⋆x` of every two-vector `x`.
  have key : D ∘ₗ (LinearMap.id - (o.hodgeStar hkl).toLinearMap) = 0 := by
    refine linearMap_ext_inner_ιMulti_two fun a b u w ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      LinearEquiv.coe_toLinearMap, LinearMap.zero_apply, inner_zero_left,
      inner_lieMap_left (inner_apply_left hJ), D, exteriorPower.lieMap_two_apply_ιMulti,
      inner_add_right, inner_sub_left, o.inner_hodgeStar_ιMulti_two hkl, inner_ιMulti_two,
      o.volumeForm_robust e he, Basis.det_apply, Matrix.det_fin_four]
    simp only [e.inner_eq_sum_repr, conj_trivial, Fin.sum_univ_four, Basis.toMatrix_apply,
      OrthonormalBasis.coe_toBasis_repr_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      repr_apply h₀ h₂]
    ring
  have h := LinearMap.congr_fun key η
  rw [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, LinearEquiv.coe_toLinearMap,
      hη,
    sub_neg_eq_add, map_add, LinearMap.zero_apply] at h
  rwa [← two_smul ℝ (D η), smul_eq_zero, or_iff_right two_ne_zero] at h

include he h₀ h₂ in
/-- *The self-dual part of $`\xi \land J a - J \xi \land a` is $`\langle \xi, a \rangle \omega`*:
$`z + \star z = 2 \langle \xi, a \rangle \omega` for $`z = \xi \land J a - J \xi \land a`. For
$`a = \xi` a unit vector this says that $`2 \xi \land J \xi - \omega` is anti-self-dual. -/
theorem ιMulti_sub_ιMulti_add_hodgeStar (ξ a : V) :
    ιMulti ℝ 2 ![ξ, J a] - ιMulti ℝ 2 ![J ξ, a] +
        o.hodgeStar hkl (ιMulti ℝ 2 ![ξ, J a] - ιMulti ℝ 2 ![J ξ, a]) =
      (2 * ⟪ξ, a⟫) • J.kahlerForm := by
  have hJ := inner_apply_apply_of_orthonormalBasis h₀ h₂
  refine ext_inner_ιMulti_two fun u w ↦ ?_
  simp only [map_sub, inner_add_left, inner_sub_left, real_inner_smul_left,
    inner_kahlerForm_ιMulti hJ, o.inner_hodgeStar_ιMulti_two hkl, inner_ιMulti_two,
    o.volumeForm_robust e he, Basis.det_apply, Matrix.det_fin_four]
  simp only [e.inner_eq_sum_repr, conj_trivial, Fin.sum_univ_four, Basis.toMatrix_apply,
    OrthonormalBasis.coe_toBasis_repr_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    repr_apply h₀ h₂]
  ring

include he h₀ h₂ in
/-- *The star of a complex line*: for the complex orientation,
$`\star(x \land J x) = \|x\|^2 \omega - x \land J x`. For a unit vector {lean}`x` this is the
complex line $`u \land J u` orthogonal to {lean}`x` and {lean}`J x`, since
$`\omega = x \land J x + u \land J u` in a unitary frame starting with {lean}`x`.
-/
theorem hodgeStar_ιMulti_apply (x : V) :
    o.hodgeStar hkl (ιMulti ℝ 2 ![x, J x]) = ‖x‖ ^ 2 • J.kahlerForm - ιMulti ℝ 2 ![x, J x] := by
  have h := ιMulti_sub_ιMulti_add_hodgeStar h₀ h₂ hkl he x x
  have hz : ιMulti ℝ 2 ![x, J x] - ιMulti ℝ 2 ![J x, x] = (2 : ℝ) • ιMulti ℝ 2 ![x, J x] :=
    ext_inner_ιMulti_two fun u w ↦ by
      rw [inner_sub_left, real_inner_smul_left, inner_ιMulti_two, inner_ιMulti_two]
      ring
  rw [hz, map_smul, real_inner_self_eq_norm_sq, ← smul_add, mul_smul] at h
  exact eq_sub_of_add_eq' (smul_right_injective (⋀[ℝ]^2 V) two_ne_zero h)

include he h₀ h₂ in
/-- *A {lean}`J`-invariant two-form is a multiple of $`\omega` plus an anti-self-dual form*: for
$`D_J \eta = 0`, $`\eta = (\langle \omega, \eta \rangle / 2) \omega + (\eta - \star\eta) / 2`. -/
theorem eq_smul_kahlerForm_add_of_lieMap_eq_zero {η : ⋀[ℝ]^2 V}
    (hη : lieMap 2 J.toLinearMap η = 0) :
    η = (⟪J.kahlerForm, η⟫ / 2) • J.kahlerForm + (2⁻¹ : ℝ) • (η - o.hodgeStar hkl η) := by
  set p := (2⁻¹ : ℝ) • (η + o.hodgeStar hkl η)
  set m := (2⁻¹ : ℝ) • (η - o.hodgeStar hkl η)
  have hp : o.hodgeStar hkl p = p := o.hodgeStar_smul_add_hodgeStar even_two hkl η
  have hm : o.hodgeStar hkl m = -m := o.hodgeStar_smul_sub_hodgeStar even_two hkl η
  have hpm : p + m = η := by simp only [p, m]; module
  -- The self-dual part `p` is `J`-invariant, as `η` and its anti-self-dual part are.
  have hDp : lieMap 2 J.toLinearMap p = 0 := by
    have h := congrArg (lieMap 2 J.toLinearMap) hpm
    rwa [map_add, lieMap_of_hodgeStar_eq_neg h₀ h₂ hkl he hm, add_zero, hη] at h
  have h2 := lieMap_lieMap_of_hodgeStar_eq_self h₀ h₂ hkl he hp
  rw [hDp, map_zero] at h2
  have hω : ⟪J.kahlerForm, p⟫ = ⟪J.kahlerForm, η⟫ := by
    rw [← hpm, inner_add_right, inner_kahlerForm_eq_zero_of_hodgeStar_eq_neg h₀ h₂ hkl he hm,
      add_zero]
  rw [hω] at h2
  calc η = p + m := hpm.symm
    _ = _ := by
      congr 1
      linear_combination (norm := module) (4⁻¹ : ℝ) • h2

include he h₀ h₂ in
/-- *A two-form whose self-dual part is a multiple of $`\omega` is {lean}`J`-invariant*: if
$`\eta + \star\eta = c \omega`, then $`D_J \eta = 0`, so {lean}`η` has no $`(2,0) + (0,2)` part.
This is the converse of {name}`eq_smul_kahlerForm_add_of_lieMap_eq_zero`: {lean}`η` is
$`(c / 2) \omega` plus its anti-self-dual part, and both are {lean}`J`-invariant. -/
theorem lieMap_eq_zero_of_add_hodgeStar_eq_smul {η : ⋀[ℝ]^2 V} {c : ℝ}
    (hη : η + o.hodgeStar hkl η = c • J.kahlerForm) : lieMap 2 J.toLinearMap η = 0 := by
  set m := (2⁻¹ : ℝ) • (η - o.hodgeStar hkl η)
  have hm : o.hodgeStar hkl m = -m := o.hodgeStar_smul_sub_hodgeStar even_two hkl η
  have hpm : η = (2⁻¹ * c : ℝ) • J.kahlerForm + m := by
    rw [mul_smul, ← hη]
    module
  rw [hpm, map_add, map_smul, lieMap_kahlerForm, smul_zero, zero_add,
    lieMap_of_hodgeStar_eq_neg h₀ h₂ hkl he hm]

end Frame

end TauCeti.AlmostComplexStructure
