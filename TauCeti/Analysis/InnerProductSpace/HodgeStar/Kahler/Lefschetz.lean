/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HodgeStar.Contraction
public import TauCeti.Analysis.InnerProductSpace.HodgeStar.Kahler.Basic
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Coordinates
import TauCeti.LinearAlgebra.CliffordAlgebra.Contraction
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
import TauCeti.LinearAlgebra.ExteriorPower.NumberOperator
import TauCeti.LinearAlgebra.ExteriorPower.WedgePairing
import scripts.DocRoles

set_option doc.verso true

/-!
# The Lefschetz operator and its adjoint

Let $`V` be a finite-dimensional real inner product space of dimension $`2n` with an orthogonal
almost complex structure $`J`, and let $`\omega \in \bigwedge^2 V` be its Kähler two-vector
{name}`TauCeti.AlmostComplexStructure.kahlerForm`. The *Lefschetz operator*
$`L = \omega \land \cdot` maps $`\bigwedge^k V` to $`\bigwedge^{k+2} V`, and the *dual Lefschetz
operator* $`\Lambda` is its adjoint for the inner products of the exterior powers. This file proves
the basic commutator identity of the pointwise Lefschetz algebra,

  $`[\Lambda, L] = (n - k) \operatorname{Id}` on $`\bigwedge^k V`,

which is pure linear algebra: no closedness of a fundamental form is involved. At a point of a
Hermitian manifold, $`V` is the tangent space with its metric and complex structure, and $`L` and
$`\Lambda` act on forms through the musical identification
{name (scope := "TauCeti.Analysis.InnerProductSpace.AlternatingForm")}`TauCeti.alternatingFormEquiv`.

The proof writes $`\omega = \frac{1}{2} \sum_i b_i \land J b_i` in an orthonormal basis $`b`, so
that $`\Lambda = \frac{1}{2} \sum_i \iota_{J b_i} \iota_{b_i}` with $`\iota_u` the contraction by
$`\langle u, \cdot \rangle`. Contracting $`\omega \land x` gives
$`\iota_u (\omega \land x) = J u \land x + \omega \land \iota_u x`, that is
$`[\iota_u, L] = \varepsilon_{J u}`, so that
$`[\Lambda, L] = \frac{1}{2} \sum_i (\iota_{J b_i} \varepsilon_{J b_i} - \varepsilon_{b_i} \iota_{b_i})`.
The Koszul identity $`\iota_u \varepsilon_u + \varepsilon_u \iota_u = \|u\|^2` and the number
operator $`\sum_i \varepsilon_{b_i} \iota_{b_i} = k` on $`\bigwedge^k V`, applied to the orthonormal
bases $`b` and $`J b`, give $`\frac{1}{2} (2n - k - k) = n - k`.

## Main definitions

* {forward}`TauCeti.AlmostComplexStructure.lefschetz` applied to $`J` and $`k`: the Lefschetz
  operator $`L : \bigwedge^k V \to \bigwedge^{k+2} V`, $`x \mapsto \omega \land x`.
* {forward}`TauCeti.AlmostComplexStructure.dualLefschetz` applied to $`J` and $`k`: its adjoint
  $`\Lambda : \bigwedge^{k+2} V \to \bigwedge^k V`.

## Main results

* {forward (full := TauCeti.AlmostComplexStructure.contractLeft_kahlerForm_mul)}`contractLeft_kahlerForm_mul`:
  $`\iota_u (\omega \land x) = J u \land x + \omega \land \iota_u x` in the exterior algebra.
* {forward (full := TauCeti.AlmostComplexStructure.dualLefschetz_eq_sum)}`dualLefschetz_eq_sum`:
  $`\Lambda = \frac{1}{2} \sum_i \iota_{J b_i} \iota_{b_i}` for every orthonormal basis $`b`.
* {forward (full := TauCeti.AlmostComplexStructure.dualLefschetz_lefschetz_sub_lefschetz_dualLefschetz)}`dualLefschetz_lefschetz_sub_lefschetz_dualLefschetz`:
  $`[\Lambda, L] = (n - k) \operatorname{Id}` on $`\bigwedge^k V` for $`k \ge 2`, and
  {forward (full := TauCeti.AlmostComplexStructure.dualLefschetz_lefschetz_of_lt_two)}`dualLefschetz_lefschetz_of_lt_two`:
  $`\Lambda L = (n - k) \operatorname{Id}` on $`\bigwedge^k V` for $`k < 2`.
* {forward (full := TauCeti.AlmostComplexStructure.sum_contractLeft_contractLeft_kahlerForm_mul_sub_kahlerForm_mul_sum)}`sum_contractLeft_contractLeft_kahlerForm_mul_sub_kahlerForm_mul_sum`:
  the same commutator in the exterior algebra, in every degree $`k`.
* {forward (full := TauCeti.AlmostComplexStructure.zeroEquiv_dualLefschetz_zero)}`zeroEquiv_dualLefschetz_zero`:
  on two-vectors, $`\Lambda y = \langle \omega, y \rangle` in degree zero, and
  {forward (full := TauCeti.AlmostComplexStructure.zeroEquiv_dualLefschetz_kahlerForm)}`zeroEquiv_dualLefschetz_kahlerForm`:
  $`\Lambda \omega = n`.

## References

* D. Huybrechts, _Complex Geometry: An Introduction_, Springer (2005), §1.2.
* P. Griffiths and J. Harris, _Principles of Algebraic Geometry_, Wiley (1978), Chapter 0, §7.
-/

public section

noncomputable section

open Module exteriorPower CliffordAlgebra
open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

namespace TauCeti.AlmostComplexStructure

variable (J : AlmostComplexStructure V)

/-! ### The Lefschetz operator and its adjoint -/

/-- The *Lefschetz operator* $`L = \omega \land \cdot` of an almost complex structure {lean}`J` on a
real inner product space: exterior multiplication by the Kähler two-vector $`\omega` =
{lean}`J.kahlerForm`, from the {lean}`k`-th exterior power to the $`(k + 2)`-th. Mathlib's
{lean}`exteriorPower.wedge ℝ V 2 k J.kahlerForm` is the same product with values in degree
$`2 + k`, which is not definitionally $`k + 2`. -/
def lefschetz (k : ℕ) : ⋀[ℝ]^k V →ₗ[ℝ] ⋀[ℝ]^(k + 2) V :=
  (LinearMap.mulLeft ℝ (J.kahlerForm : ExteriorAlgebra ℝ V)).restrict fun _ hx ↦
    add_comm 2 k ▸ SetLike.mul_mem_graded J.kahlerForm.property hx

/-- The Lefschetz operator is left multiplication by $`\omega` in the exterior algebra. -/
@[simp]
theorem coe_lefschetz_apply (k : ℕ) (x : ⋀[ℝ]^k V) :
    (J.lefschetz k x : ExteriorAlgebra ℝ V) = J.kahlerForm * x :=
  (rfl)

/-- The Lefschetz operator is also exterior multiplication by $`\omega` on the right,
$`L x = x \land \omega`, since $`\omega` is central
({name}`TauCeti.AlmostComplexStructure.commute_kahlerForm`). -/
theorem lefschetz_eq_wedge (k : ℕ) (x : ⋀[ℝ]^k V) :
    J.lefschetz k x = exteriorPower.wedge ℝ V k 2 x J.kahlerForm :=
  Subtype.ext <| by rw [coe_lefschetz_apply, coe_wedge, (J.commute_kahlerForm x).eq]

/-- The *dual Lefschetz operator* $`\Lambda : \bigwedge^{k+2} V \to \bigwedge^k V`, the adjoint of
the Lefschetz operator $`L = \omega \land \cdot` for the inner products of the exterior powers. -/
def dualLefschetz (k : ℕ) : ⋀[ℝ]^(k + 2) V →ₗ[ℝ] ⋀[ℝ]^k V :=
  LinearMap.adjoint (J.lefschetz k)

/-- The dual Lefschetz operator is the adjoint of the Lefschetz operator. -/
theorem dualLefschetz_def (k : ℕ) : J.dualLefschetz k = LinearMap.adjoint (J.lefschetz k) :=
  (rfl)

/-- The adjoint of the Lefschetz operator is the dual Lefschetz operator. -/
@[simp]
theorem adjoint_lefschetz (k : ℕ) : LinearMap.adjoint (J.lefschetz k) = J.dualLefschetz k :=
  (rfl)

/-- The adjoint of the dual Lefschetz operator is the Lefschetz operator. -/
@[simp]
theorem adjoint_dualLefschetz (k : ℕ) : LinearMap.adjoint (J.dualLefschetz k) = J.lefschetz k :=
  LinearMap.adjoint_adjoint _

/-- $`\langle L x, y \rangle = \langle x, \Lambda y \rangle`. -/
theorem inner_lefschetz_left (k : ℕ) (x : ⋀[ℝ]^k V) (y : ⋀[ℝ]^(k + 2) V) :
    ⟪J.lefschetz k x, y⟫ = ⟪x, J.dualLefschetz k y⟫ :=
  (LinearMap.adjoint_inner_right _ x y).symm

/-- $`\langle \Lambda y, x \rangle = \langle y, L x \rangle`. -/
theorem inner_dualLefschetz_left (k : ℕ) (y : ⋀[ℝ]^(k + 2) V) (x : ⋀[ℝ]^k V) :
    ⟪J.dualLefschetz k y, x⟫ = ⟪y, J.lefschetz k x⟫ :=
  LinearMap.adjoint_inner_left _ x y

section Basis

variable {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)

/-- The Lefschetz operator in an orthonormal basis {lean}`b`:
$`L = \frac{1}{2} \sum_i \varepsilon_{b_i} \varepsilon_{J b_i}`, with $`\varepsilon_u` exterior
multiplication by $`u`. -/
theorem lefschetz_eq_sum (k : ℕ) :
    J.lefschetz k = (2⁻¹ : ℝ) • ∑ i,
      ExteriorAlgebra.wedgeLeft (b i) (k + 1) ∘ₗ ExteriorAlgebra.wedgeLeft (J (b i)) k := by
  refine LinearMap.ext fun x ↦ Subtype.ext ?_
  simp [coe_kahlerForm J b, Finset.sum_mul, mul_assoc]

/-- The dual Lefschetz operator in an orthonormal basis {lean}`b`:
$`\Lambda = \frac{1}{2} \sum_i \iota_{J b_i} \iota_{b_i}`, with $`\iota_u` the contraction by
$`\langle u, \cdot \rangle`. -/
theorem dualLefschetz_eq_sum (k : ℕ) :
    J.dualLefschetz k = (2⁻¹ : ℝ) • ∑ i,
      koszulDifferential (innerₗ V (J (b i))) k ∘ₗ koszulDifferential (innerₗ V (b i)) (k + 1) := by
  rw [dualLefschetz_def, lefschetz_eq_sum J b]
  simp [map_sum, LinearMap.adjoint_comp, adjoint_wedgeLeft]

/-- The dual Lefschetz operator in the exterior algebra, in an orthonormal basis {lean}`b`:
$`\Lambda y = \frac{1}{2} \sum_i \iota_{J b_i} \iota_{b_i} y`. -/
theorem coe_dualLefschetz_apply (k : ℕ) (y : ⋀[ℝ]^(k + 2) V) :
    (J.dualLefschetz k y : ExteriorAlgebra ℝ V) = (2⁻¹ : ℝ) • ∑ i,
      contractLeft (Q := (0 : QuadraticForm ℝ V)) (innerₗ V (J (b i)))
        (contractLeft (innerₗ V (b i)) y) := by
  simp [dualLefschetz_eq_sum J b]

end Basis

/-- The Lefschetz operator sends $`1 \in \bigwedge^0 V` to the Kähler two-vector $`\omega`. -/
@[simp]
theorem lefschetz_zero_ιMulti (v : Fin 0 → V) :
    J.lefschetz 0 (ιMulti ℝ 0 v) = J.kahlerForm := by
  ext
  simp [ExteriorAlgebra.ιMulti_apply]

/-- In degree zero the dual Lefschetz operator is the inner product with the Kähler two-vector:
$`\Lambda y = \langle \omega, y \rangle` for $`y \in \bigwedge^2 V`, under
$`\bigwedge^0 V \simeq \mathbb{R}`. -/
@[simp]
theorem zeroEquiv_dualLefschetz_zero (y : ⋀[ℝ]^2 V) :
    zeroEquiv ℝ V (J.dualLefschetz 0 y) = ⟪J.kahlerForm, y⟫ := by
  have h : J.dualLefschetz 0 y =
      zeroEquiv ℝ V (J.dualLefschetz 0 y) • ιMulti ℝ 0 (Fin.elim0 : Fin 0 → V) :=
    (zeroEquiv ℝ V).injective (by simp)
  have hinner := inner_dualLefschetz_left J 0 y (ιMulti ℝ 0 Fin.elim0)
  rw [lefschetz_zero_ιMulti, h, real_inner_smul_left, inner_ιMulti_ιMulti] at hinner
  simpa [real_inner_comm] using hinner

/-! ### The commutator $`[\Lambda, L]` -/

variable {J} (hJ : ∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫)
include hJ

/-- *Contraction commutes with $`L` up to {lean}`J`*: for an orthogonal {lean}`J`,
$`\iota_u (\omega \land x) = J u \land x + \omega \land \iota_u x` in the exterior algebra, where
$`\iota_u` is the contraction by $`\langle u, \cdot \rangle`. Equivalently
$`[\iota_u, L] = \varepsilon_{J u}`, because the contraction of $`\omega` by
$`\langle u, \cdot \rangle` is {lean}`J u`. -/
theorem contractLeft_kahlerForm_mul (u : V) (x : ExteriorAlgebra ℝ V) :
    contractLeft (Q := (0 : QuadraticForm ℝ V)) (innerₗ V u) (J.kahlerForm * x) =
      ExteriorAlgebra.ι ℝ (J u) * x +
        J.kahlerForm * contractLeft (Q := (0 : QuadraticForm ℝ V)) (innerₗ V u) x := by
  rw [contractLeft_mul, contractLeft_kahlerForm hJ,
    ExteriorAlgebra.involute_of_mem_exteriorPower J.kahlerForm.property]
  simp

/-- The commutator $`[\Lambda, L]` in the exterior algebra, before the number operators are
evaluated: with $`b` the standard orthonormal basis,
$`\sum_i \iota_{J b_i} \iota_{b_i} (\omega \land x) = (\dim V) x - \sum_i \varepsilon_{b_i} \iota_{b_i} x - \sum_i \varepsilon_{J b_i} \iota_{J b_i} x + \omega \land \sum_i \iota_{J b_i} \iota_{b_i} x`.
-/
private theorem sum_contractLeft_contractLeft_kahlerForm_mul (x : ExteriorAlgebra ℝ V) :
    ∑ i, contractLeft (Q := (0 : QuadraticForm ℝ V)) (innerₗ V (J (stdOrthonormalBasis ℝ V i)))
        (contractLeft (innerₗ V (stdOrthonormalBasis ℝ V i)) (J.kahlerForm * x)) =
      (finrank ℝ V : ℝ) • x -
        ∑ i, ExteriorAlgebra.ι ℝ (stdOrthonormalBasis ℝ V i) *
          contractLeft (Q := (0 : QuadraticForm ℝ V)) (innerₗ V (stdOrthonormalBasis ℝ V i)) x -
        ∑ i, ExteriorAlgebra.ι ℝ (J (stdOrthonormalBasis ℝ V i)) *
          contractLeft (Q := (0 : QuadraticForm ℝ V)) (innerₗ V (J (stdOrthonormalBasis ℝ V i))) x +
        J.kahlerForm * ∑ i,
          contractLeft (Q := (0 : QuadraticForm ℝ V)) (innerₗ V (J (stdOrthonormalBasis ℝ V i)))
            (contractLeft (innerₗ V (stdOrthonormalBasis ℝ V i)) x) := by
  set b := stdOrthonormalBasis ℝ V
  -- Each term is `ι_{J b} (J b ∧ x + ω ∧ ι_b x)`, which is
  -- `x - J b ∧ ι_{J b} x - b ∧ ι_b x + ω ∧ ι_{J b} ι_b x`,
  -- using `[ι_u, L] = ε_{J u}` twice, `⟪J b, J b⟫ = 1` and `J (J b) = -b`.
  have h (i) : contractLeft (Q := (0 : QuadraticForm ℝ V)) (innerₗ V (J (b i)))
      (contractLeft (innerₗ V (b i)) (J.kahlerForm * x)) =
      x - ExteriorAlgebra.ι ℝ (b i) *
          contractLeft (Q := (0 : QuadraticForm ℝ V)) (innerₗ V (b i)) x -
        ExteriorAlgebra.ι ℝ (J (b i)) *
          contractLeft (Q := (0 : QuadraticForm ℝ V)) (innerₗ V (J (b i))) x +
        J.kahlerForm * contractLeft (Q := (0 : QuadraticForm ℝ V)) (innerₗ V (J (b i)))
          (contractLeft (innerₗ V (b i)) x) := by
    simp [contractLeft_kahlerForm_mul hJ, contractLeft_ι_mul, hJ]
    abel
  simp [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum, Nat.cast_smul_eq_nsmul]

/-- *The commutator of the dual Lefschetz and Lefschetz operators* in the exterior algebra: for
$`x \in \bigwedge^k V` and $`\Lambda_a = \frac{1}{2} \sum_i \iota_{J b_i} \iota_{b_i}` with $`b` the
standard orthonormal basis, $`\Lambda_a (\omega \land x) - \omega \land \Lambda_a x = (n - k) x`
with $`2n = \dim V`. Unlike {forward}`dualLefschetz_lefschetz_sub_lefschetz_dualLefschetz`, this
holds in every degree {lean}`k`. -/
theorem sum_contractLeft_contractLeft_kahlerForm_mul_sub_kahlerForm_mul_sum
    {k : ℕ} {x : ExteriorAlgebra ℝ V} (hx : x ∈ ⋀[ℝ]^k V) :
    (2⁻¹ : ℝ) • ∑ i, contractLeft (Q := (0 : QuadraticForm ℝ V))
        (innerₗ V (J (stdOrthonormalBasis ℝ V i)))
        (contractLeft (innerₗ V (stdOrthonormalBasis ℝ V i)) (J.kahlerForm * x)) -
      J.kahlerForm * ((2⁻¹ : ℝ) • ∑ i, contractLeft (Q := (0 : QuadraticForm ℝ V))
        (innerₗ V (J (stdOrthonormalBasis ℝ V i)))
        (contractLeft (innerₗ V (stdOrthonormalBasis ℝ V i)) x)) =
      ((finrank ℝ V : ℝ) / 2 - k) • x := by
  set b := stdOrthonormalBasis ℝ V
  -- The number operators of `b` and of the orthonormal basis `J b` are both `k` on `⋀ᵏ V`.
  have hN (b' : OrthonormalBasis (Fin (finrank ℝ V)) ℝ V) : ∑ i, ExteriorAlgebra.ι ℝ (b' i) *
      contractLeft (Q := (0 : QuadraticForm ℝ V)) (innerₗ V (b' i)) x = (k : ℝ) • x := by
    simpa [b'.toBasis_coord_real, Nat.cast_smul_eq_nsmul] using
      b'.toBasis.sum_ι_mul_contractLeft_coord hx
  have hJe (v : V) : J.linearEquiv.isometryOfInner hJ v = J v :=
    congrFun (LinearEquiv.coe_isometryOfInner _ hJ) v
  have hJb := hN (b.map (J.linearEquiv.isometryOfInner hJ))
  simp only [OrthonormalBasis.map_apply, hJe] at hJb
  rw [sum_contractLeft_contractLeft_kahlerForm_mul hJ, hN b, hJb, mul_smul_comm]
  module

/-- *$`[\Lambda, L] = (n - k) \operatorname{Id}` on $`\bigwedge^k V`* for $`k \ge 2`, where
$`\dim V = 2n`: for $`x \in \bigwedge^{k+2} V`, $`\Lambda(L(x)) - L(\Lambda(x)) = (n - (k + 2)) x`.
-/
theorem dualLefschetz_lefschetz_sub_lefschetz_dualLefschetz (k : ℕ) (x : ⋀[ℝ]^(k + 2) V) :
    J.dualLefschetz (k + 2) (J.lefschetz (k + 2) x) - J.lefschetz k (J.dualLefschetz k x) =
      ((finrank ℝ V : ℝ) / 2 - (k + 2)) • x := by
  ext
  simpa [coe_dualLefschetz_apply (b := stdOrthonormalBasis ℝ V)] using
    sum_contractLeft_contractLeft_kahlerForm_mul_sub_kahlerForm_mul_sum hJ x.property

/-- *$`\Lambda L = (n - k) \operatorname{Id}` on $`\bigwedge^k V`* for $`k < 2`, where
$`\dim V = 2n`: in these degrees $`\Lambda` vanishes, so the commutator $`[\Lambda, L]` is
$`\Lambda L`. -/
theorem dualLefschetz_lefschetz_of_lt_two {k : ℕ} (hk : k < 2) (x : ⋀[ℝ]^k V) :
    J.dualLefschetz k (J.lefschetz k x) = ((finrank ℝ V : ℝ) / 2 - k) • x := by
  ext
  simpa [coe_dualLefschetz_apply (b := stdOrthonormalBasis ℝ V),
    ExteriorAlgebra.contractLeft_contractLeft_eq_zero_of_lt_two _ _ hk x.property] using
    sum_contractLeft_contractLeft_kahlerForm_mul_sub_kahlerForm_mul_sum hJ x.property

/-- *$`\Lambda \omega = n`*, where $`\dim V = 2n`: the dual Lefschetz operator sends the Kähler
two-vector to $`n` under $`\bigwedge^0 V \simeq \mathbb{R}`. -/
theorem zeroEquiv_dualLefschetz_kahlerForm :
    zeroEquiv ℝ V (J.dualLefschetz 0 J.kahlerForm) = (finrank ℝ V : ℝ) / 2 := by
  rw [zeroEquiv_dualLefschetz_zero, inner_kahlerForm_self hJ]

end TauCeti.AlmostComplexStructure
