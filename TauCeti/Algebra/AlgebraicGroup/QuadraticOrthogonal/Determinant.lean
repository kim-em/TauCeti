/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HopfAlgebra.TensorProduct
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Yoneda
public import TauCeti.Algebra.AlgebraicGroup.Product
public import TauCeti.Algebra.AlgebraicGroup.QuadraticOrthogonal.DetKernel
public import TauCeti.Algebra.AlgebraicGroup.RootsOfUnity.Basic
public import TauCeti.Algebra.Group.Prod
public import TauCeti.LinearAlgebra.QuadraticForm.DiscrNondegenerate
import TauCeti.Algebra.Group.Pow
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Scalar
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unique
import scripts.DocRoles

set_option doc.verso true

/-!
# The determinant on an orthogonal group scheme, and $`O(q) = \mu_2 \times \operatorname{SO}(q)` in
odd rank

Fix a commutative ring $`R` and a quadratic form $`q` on $`R^n`, with orthogonal group scheme
$`O(q)` ({forward}`TauCeti.QuadraticOrthogonal`) and its determinant-one subgroup scheme
$`\ker(\det) \subseteq O(q)` ({name}`TauCeti.QuadraticOrthogonal.detKernelCoordinateHopfAlgebra`).
Nothing is assumed of $`2`.

## The determinant

If $`q` is nondegenerate ({name}`QuadraticForm.IsDiscrNondegenerate`: the discriminant is a unit in
even rank, the half-discriminant in odd rank), then every point $`g` of $`O(q)` with values in an
$`R`-algebra has $`\det g^2 = 1`, so the determinant is a character $`O(q) \to \mu_2`
({forward (full := TauCeti.QuadraticOrthogonal.det_sq_eq_one_of_mem_pointsSubgroup)}`det_sq_eq_one_of_mem_pointsSubgroup`).
In even rank or with $`2` invertible this is the classical argument with the polar form; in odd rank
over a ring where $`2` is not invertible the polar form is degenerate, and the statement comes from
the half-discriminant, which a linear endomorphism $`f` scales by $`\det f^2`
({name}`QuadraticForm.halfDiscr_comp`).

## Multiplication by signs

A scalar $`\zeta` with $`\zeta^2 = 1` preserves every quadratic form, so there is a homomorphism of
group schemes

```
μ₂ × ker(det) → O(q),   (ζ, g) ↦ ζ • g,
```

for every $`q` and every $`n`. This file constructs it on points
({forward (full := TauCeti.QuadraticOrthogonal.scalarMulPoints)}`scalarMulPoints`) and as a morphism
of coordinate Hopf algebras
({forward (full := TauCeti.QuadraticOrthogonal.scalarMulMap)}`scalarMulMap`). Its kernel consists of
the pairs $`(\zeta, \zeta \cdot 1)` with $`\zeta^n = 1`
({forward (full := TauCeti.QuadraticOrthogonal.mem_ker_scalarMulPoints_iff)}`mem_ker_scalarMulPoints_iff`),
and it multiplies the determinant by $`\zeta^n`
({forward (full := TauCeti.QuadraticOrthogonal.det_scalarMulPoints)}`det_scalarMulPoints`).

For $`n` odd, $`\zeta^n = \zeta`. The sign is then the determinant of the product, and when $`q` is
nondegenerate the point $`p` of $`O(q)` is the image of $`(\det p, \det p \cdot p)`. So
multiplication is bijective on points with values in every $`R`-algebra
({forward (full := TauCeti.QuadraticOrthogonal.scalarMulPoints_bijective)}`scalarMulPoints_bijective`,
{forward (full := TauCeti.QuadraticOrthogonal.scalarMulPointsEquiv)}`scalarMulPointsEquiv`), and
therefore an isomorphism of group schemes:
{forward (full := TauCeti.QuadraticOrthogonal.isIso_scalarMulMap)}`isIso_scalarMulMap` and
{forward (full := TauCeti.QuadraticOrthogonal.scalarMulIso)}`scalarMulIso`. For $`n` odd and $`q`
nondegenerate, $`\ker(\det) \subseteq O(q)` is the special orthogonal group scheme
$`\operatorname{SO}(q)`, and this is the isomorphism
$`\mu_2 \times \operatorname{SO}(q) \cong O(q)`. For $`n` even the kernel is the antidiagonal
$`\mu_2`, so there is no such decomposition.

In rank one $`\ker(\det)` is trivial
({name (full := TauCeti.QuadraticOrthogonal.detKernelPointsSubgroup_fin_one_eq_bot)}`detKernelPointsSubgroup_fin_one_eq_bot`),
and the orthogonal group of a nondegenerate form is $`\mu_2`
({forward (full := TauCeti.QuadraticOrthogonal.mem_pointsSubgroup_fin_one_iff)}`mem_pointsSubgroup_fin_one_iff`).
For $`q = x^2` over $`\mathbb{F}_2` this exhibits an orthogonal group scheme of a nondegenerate form
that is not smooth.

## Main definitions

* {forward}`TauCeti.QuadraticOrthogonal.scalarMulPoints`: the homomorphism
  $`(\zeta, g) \mapsto \zeta \cdot g` on points with values in any $`R`-algebra, and
  {forward}`TauCeti.QuadraticOrthogonal.scalarMulPointsEquiv`, the isomorphism of groups it gives
  for $`n` odd and $`q` nondegenerate.
* {forward}`TauCeti.QuadraticOrthogonal.muTwoProductHopfAlgebra`: the coordinate Hopf algebra
  $`R[\mathbb{Z}/2] \otimes_{R} O(\ker(\det))` of $`\mu_2 \times \ker(\det)`, with its points
  identification {forward}`TauCeti.QuadraticOrthogonal.muTwoProductPointsMulEquiv`.
* {forward}`TauCeti.QuadraticOrthogonal.scalarMulMap`: the coordinate morphism
  $`O(O(q)) \longrightarrow O(\mu_2 \times \ker(\det))` of multiplication.
* {forward}`TauCeti.QuadraticOrthogonal.scalarMulIso`: for $`n` odd and $`q` nondegenerate, the
  isomorphism of coordinate Hopf algebras $`O(O(q)) \cong O(\mu_2 \times \operatorname{SO}(q))`.

## Main results

* {forward}`TauCeti.QuadraticOrthogonal.det_sq_eq_one_of_mem_pointsSubgroup`: the determinant of a
  point of the orthogonal group scheme of a nondegenerate form squares to one.
* {forward}`TauCeti.QuadraticOrthogonal.mem_ker_scalarMulPoints_iff`,
  {forward}`TauCeti.QuadraticOrthogonal.scalarMulPoints_bijective`: the kernel of multiplication,
  and its bijectivity on points in odd rank.
* {forward}`TauCeti.QuadraticOrthogonal.coe_scalarMulPointsEquiv_symm_fst`,
  {forward}`TauCeti.QuadraticOrthogonal.coe_scalarMulPointsEquiv_symm_snd`: the inverse sends $`p`
  to $`(\det p, \det p \cdot p)`.
* {forward}`TauCeti.QuadraticOrthogonal.mem_pointsSubgroup_fin_one_iff`: in rank one, the points of
  the orthogonal group scheme of a nondegenerate form are the square roots of unity.
* {forward}`TauCeti.QuadraticOrthogonal.pointsMulEquiv_toConv_comp_scalarMulMap`: on points, in any
  universe, the coordinate morphism is $`(\zeta, g) \mapsto \zeta \cdot g`.
* {forward}`TauCeti.QuadraticOrthogonal.isIso_scalarMulMap`: for $`n` odd and $`q` nondegenerate,
  multiplication $`\mu_2 \times \operatorname{SO}(q) \to O(q)` is an isomorphism of group schemes.
* {forward}`TauCeti.QuadraticOrthogonal.muTwoProductPointsMulEquiv_toConv_comp_scalarMulIso_inv`: on
  points, the inverse isomorphism is $`p \mapsto (\det p, \det p \cdot p)`.

## References

* B. Conrad, _Reductive group schemes_, Appendix C: Theorem C.1.5 for the orthogonal group scheme of
  a nondegenerate quadratic space, and Theorem C.2.11 with Remark C.2.12 for the special orthogonal
  group scheme and the decomposition $`\mu_2 \times \operatorname{SO}(q) \cong O(q)` in odd rank.

The coordinate morphism is recovered from its natural action on points through
{name}`TauCeti.CommHopfAlgCat.homOfPointsMap`, and is an isomorphism because the functor of points
is fully faithful ({name}`TauCeti.CommHopfAlgCat.isIso_of_isIso_mapPointsFunctor`).
-/

public section

open CategoryTheory Matrix WithConv TensorProduct
open QuadraticForm (IsDiscrNondegenerate baseChangeForm)

namespace TauCeti.QuadraticOrthogonal

universe u w

variable (R : Type u) [CommRing R] (n : ℕ) (q : QuadraticForm R (Fin n → R))

/-! ### The determinant and scalar matrices on points -/

section MatrixPoints

variable {R n q} {A : Type w} [CommRing A] [Algebra R A]

/-- *The determinant of a point of $`O(q)` squares to one* when {lean}`q` is nondegenerate, with no
assumption on $`2` or on the rank. -/
theorem det_sq_eq_one_of_mem_pointsSubgroup (hq : IsDiscrNondegenerate q) {g : GL (Fin n) A}
    (hg : g ∈ pointsSubgroup R n q A) : (g : Matrix (Fin n) (Fin n) A).det ^ 2 = 1 := by
  have h : (baseChangeForm q A).comp (g : Matrix (Fin n) (Fin n) A).mulVecLin =
      baseChangeForm q A := by
    ext x
    rw [QuadraticMap.comp_apply, Matrix.mulVecLin_apply]
    exact (mem_pointsSubgroup_iff g).mp hg x
  rw [← Matrix.det_mulVecLin]
  exact (hq.baseChangeForm A).det_sq_eq_one h

/-- The determinant of a point of $`O(q)` is a square root of unity when {lean}`q` is nondegenerate.
-/
theorem det_mem_rootsOfUnity_of_mem_pointsSubgroup (hq : IsDiscrNondegenerate q)
    {g : GL (Fin n) A} (hg : g ∈ pointsSubgroup R n q A) :
    Matrix.GeneralLinearGroup.det g ∈ rootsOfUnity 2 A := by
  rw [mem_rootsOfUnity, Units.ext_iff, Units.val_pow_eq_pow_val,
    Matrix.GeneralLinearGroup.val_det_apply, Units.val_one]
  exact det_sq_eq_one_of_mem_pointsSubgroup hq hg

/-- *Signs preserve every quadratic form*: the scalar matrix of a unit {lean}`ζ` with $`\zeta^2 = 1`
is a point of $`O(q)`. -/
theorem scalar_mem_pointsSubgroup {ζ : Aˣ} (hζ : ζ ^ 2 = 1) :
    Matrix.GeneralLinearGroup.scalar (Fin n) ζ ∈ pointsSubgroup R n q A := by
  rw [mem_pointsSubgroup_iff]
  intro x
  rw [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal,
    Matrix.smul_mulVec, Matrix.one_mulVec, QuadraticMap.map_smul, ← sq,
    ← Units.val_pow_eq_pow_val, hζ, Units.val_one, one_smul]

variable (R n q A)

/-- *Multiplication by signs, on points*: the homomorphism
$`\mu_2(A) \times \ker(\det)(A) \to O(q)(A)`, $`(\zeta, g) \mapsto \zeta \cdot g`, from the square
roots of unity and the determinant-one matrices preserving $`q_A` to the matrices preserving $`q_A`.
-/
noncomputable def scalarMulPoints :
    rootsOfUnity 2 A × detKernelPointsSubgroup R n q A →* pointsSubgroup R n q A where
  toFun p := ⟨Matrix.GeneralLinearGroup.scalar (Fin n) (p.1 : Aˣ) * (p.2 : GL (Fin n) A),
    mul_mem (scalar_mem_pointsSubgroup ((mem_rootsOfUnity 2 _).mp p.1.property))
      ((mem_detKernelPointsSubgroup_iff _).mp p.2.property).1⟩
  map_one' := Subtype.ext (by simp)
  map_mul' p p' := Subtype.ext (by
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul, Subgroup.coe_mul]
    rw [mul_assoc, mul_assoc, ← mul_assoc _ (p.2 : GL (Fin n) A),
      Matrix.GeneralLinearGroup.scalar_commute (p'.1 : Aˣ), mul_assoc])

variable {R n q A}

/-- The matrix of $`\operatorname{scalarMulPoints}(\zeta, g)` is $`\zeta \cdot g`. -/
@[simp]
theorem coe_scalarMulPoints (p : rootsOfUnity 2 A × detKernelPointsSubgroup R n q A) :
    (scalarMulPoints R n q A p : GL (Fin n) A) =
      Matrix.GeneralLinearGroup.scalar (Fin n) (p.1 : Aˣ) * (p.2 : GL (Fin n) A) := by
  rw [scalarMulPoints, MonoidHom.coe_mk, OneHom.coe_mk]

/-- *Multiplication by the sign $`\zeta` multiplies the determinant by $`\zeta^n`*: the determinant
of $`\operatorname{scalarMulPoints}(\zeta, g)` is $`\zeta^n`. -/
theorem det_scalarMulPoints (p : rootsOfUnity 2 A × detKernelPointsSubgroup R n q A) :
    Matrix.GeneralLinearGroup.det (scalarMulPoints R n q A p : GL (Fin n) A) = (p.1 : Aˣ) ^ n := by
  have h : Matrix.GeneralLinearGroup.det (p.2 : GL (Fin n) A) = 1 :=
    ((mem_detKernelPointsSubgroup_iff_det_eq_one _).mp p.2.property).2
  rw [coe_scalarMulPoints, map_mul, Matrix.GeneralLinearGroup.det_scalar, h, mul_one,
    Fintype.card_fin]

/-- *The kernel of multiplication by signs*: the pair $`(\zeta, g)` is sent to the identity exactly
when $`g` is the scalar matrix of $`\zeta`. As $`g` has determinant one, this forces $`\zeta^n = 1`.
-/
theorem mem_ker_scalarMulPoints_iff (p : rootsOfUnity 2 A × detKernelPointsSubgroup R n q A) :
    p ∈ (scalarMulPoints R n q A).ker ↔
      (p.2 : GL (Fin n) A) = Matrix.GeneralLinearGroup.scalar (Fin n) (p.1 : Aˣ) := by
  rw [MonoidHom.mem_ker, Subtype.ext_iff, coe_scalarMulPoints, OneMemClass.coe_one,
    mul_eq_one_iff_eq_inv', inv_eq_of_mul_eq_one_left
      (Matrix.GeneralLinearGroup.scalar_mul_scalar_eq_one_of_sq_eq_one
        ((mem_rootsOfUnity 2 _).mp p.1.property))]

/-- *In odd rank, multiplication by the sign $`\zeta` multiplies the determinant by $`\zeta`*: the
determinant of $`\operatorname{scalarMulPoints}(\zeta, g)` is $`\zeta^n = \zeta`. -/
theorem det_scalarMulPoints_of_odd (hn : Odd n)
    (p : rootsOfUnity 2 A × detKernelPointsSubgroup R n q A) :
    Matrix.GeneralLinearGroup.det (scalarMulPoints R n q A p : GL (Fin n) A) = (p.1 : Aˣ) := by
  rw [det_scalarMulPoints,
    pow_eq_self_of_sq_eq_one_of_odd ((mem_rootsOfUnity 2 _).mp p.1.property) hn]

/-- *In odd rank, multiplication by signs is injective on points*: the sign is recovered as the
determinant of the product. -/
theorem scalarMulPoints_injective (hn : Odd n) : Function.Injective (scalarMulPoints R n q A) := by
  intro p p' h
  have h₁ : (p.1 : Aˣ) = p'.1 := by
    rw [← det_scalarMulPoints_of_odd hn, ← det_scalarMulPoints_of_odd hn, h]
  have h₂ := congrArg (fun x : pointsSubgroup R n q A ↦ (x : GL (Fin n) A)) h
  simp only [coe_scalarMulPoints, h₁] at h₂
  exact Prod.ext (Subtype.ext h₁) (Subtype.ext (mul_left_cancel h₂))

/-- *In odd rank, every point of the orthogonal group scheme of a nondegenerate form is a sign times
a point of determinant one*: $`p = \det p \cdot (\det p \cdot p)`, and $`\det(\det p \cdot p) = 1`.
-/
theorem scalarMulPoints_surjective (hn : Odd n) (hq : IsDiscrNondegenerate q) :
    Function.Surjective (scalarMulPoints R n q A) := by
  intro p
  have hd := det_mem_rootsOfUnity_of_mem_pointsSubgroup hq p.property
  have hd2 : Matrix.GeneralLinearGroup.det (p : GL (Fin n) A) ^ 2 = 1 :=
    (mem_rootsOfUnity 2 _).mp hd
  have hmem : Matrix.GeneralLinearGroup.scalar (Fin n)
      (Matrix.GeneralLinearGroup.det (p : GL (Fin n) A)) * (p : GL (Fin n) A) ∈
        detKernelPointsSubgroup R n q A := by
    refine (mem_detKernelPointsSubgroup_iff_det_eq_one _).mpr
      ⟨mul_mem (scalar_mem_pointsSubgroup hd2) p.property, ?_⟩
    rw [map_mul, Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin,
      pow_eq_self_of_sq_eq_one_of_odd hd2 hn, ← sq, hd2]
  refine ⟨(⟨_, hd⟩, ⟨_, hmem⟩), Subtype.ext ?_⟩
  rw [coe_scalarMulPoints, Matrix.GeneralLinearGroup.scalar_mul_cancel_left_of_sq_eq_one hd2]

/-- *In odd rank, $`O(q)(A) = \mu_2(A) \times \operatorname{SO}(q)(A)`* for a nondegenerate form
{lean}`q`: multiplication by signs is bijective on points with values in every algebra. -/
theorem scalarMulPoints_bijective (hn : Odd n) (hq : IsDiscrNondegenerate q) :
    Function.Bijective (scalarMulPoints R n q A) :=
  ⟨scalarMulPoints_injective hn, scalarMulPoints_surjective hn hq⟩

/-- *$`\mu_2(A) \times \operatorname{SO}(q)(A) \simeq_{*} \operatorname{O}(q)(A)` in odd rank*, for
a nondegenerate form {lean}`q`: multiplication by signs as an isomorphism of groups. Its inverse
sends $`p` to $`(\det p, \det p \cdot p)`. -/
noncomputable def scalarMulPointsEquiv (hn : Odd n) (hq : IsDiscrNondegenerate q) :
    rootsOfUnity 2 A × detKernelPointsSubgroup R n q A ≃* pointsSubgroup R n q A :=
  MulEquiv.ofBijective (scalarMulPoints R n q A) (scalarMulPoints_bijective hn hq)

/-- The isomorphism {name}`scalarMulPointsEquiv` is multiplication by signs. -/
@[simp]
theorem scalarMulPointsEquiv_apply (hn : Odd n) (hq : IsDiscrNondegenerate q)
    (p : rootsOfUnity 2 A × detKernelPointsSubgroup R n q A) :
    scalarMulPointsEquiv hn hq p = scalarMulPoints R n q A p := by
  rw [scalarMulPointsEquiv, MulEquiv.ofBijective_apply]

/-- *The sign of a point of $`O(q)` is its determinant*, in odd rank and for a nondegenerate
form {lean}`q`. -/
@[simp]
theorem coe_scalarMulPointsEquiv_symm_fst (hn : Odd n) (hq : IsDiscrNondegenerate q)
    (p : pointsSubgroup R n q A) :
    (((scalarMulPointsEquiv hn hq).symm p).1 : Aˣ) =
      Matrix.GeneralLinearGroup.det (p : GL (Fin n) A) := by
  obtain ⟨x, rfl⟩ := (scalarMulPointsEquiv hn hq).surjective p
  rw [MulEquiv.symm_apply_apply, scalarMulPointsEquiv_apply, det_scalarMulPoints_of_odd hn]

/-- *The determinant-one part of a point {lean}`p` of $`O(q)` is $`\det p \cdot p`*, in odd rank and
for a nondegenerate form {lean}`q`. -/
@[simp]
theorem coe_scalarMulPointsEquiv_symm_snd (hn : Odd n) (hq : IsDiscrNondegenerate q)
    (p : pointsSubgroup R n q A) :
    (((scalarMulPointsEquiv hn hq).symm p).2 : GL (Fin n) A) =
      Matrix.GeneralLinearGroup.scalar (Fin n)
        (Matrix.GeneralLinearGroup.det (p : GL (Fin n) A)) * (p : GL (Fin n) A) := by
  obtain ⟨x, rfl⟩ := (scalarMulPointsEquiv hn hq).surjective p
  rw [MulEquiv.symm_apply_apply, scalarMulPointsEquiv_apply, det_scalarMulPoints_of_odd hn,
    coe_scalarMulPoints, Matrix.GeneralLinearGroup.scalar_mul_cancel_left_of_sq_eq_one
      ((mem_rootsOfUnity 2 _).mp x.1.property)]

/-! ### Rank one -/

/-- *In rank one, the orthogonal group of a nondegenerate form is $`\mu_2`*: an invertible
$`1 \times 1` matrix preserves $`q_A` exactly when its determinant, which is its entry, squares to
one. For $`q = x^2` over $`\mathbb{F}_2` this is the group scheme $`\mu_2`, which is not smooth. -/
theorem mem_pointsSubgroup_fin_one_iff {q : QuadraticForm R (Fin 1 → R)}
    (hq : IsDiscrNondegenerate q) (g : GL (Fin 1) A) :
    g ∈ pointsSubgroup R 1 q A ↔ Matrix.GeneralLinearGroup.det g ^ 2 = 1 := by
  refine ⟨fun hg ↦ (mem_rootsOfUnity 2 _).mp (det_mem_rootsOfUnity_of_mem_pointsSubgroup hq hg),
    fun hg ↦ ?_⟩
  rw [Matrix.GeneralLinearGroup.eq_scalar_det g]
  exact scalar_mem_pointsSubgroup hg

end MatrixPoints

/-! ### The product $`\mu_2 \times \ker(\det)` and its points -/

/-- The coordinate Hopf algebra $`R[\mathbb{Z}/2] \otimes_{R} O(\ker(\det))` of the product
$`\mu_2 \times \ker(\det)` of the group scheme of square roots of unity and the determinant-one
subgroup scheme of $`O(q)`. -/
noncomputable abbrev muTwoProductHopfAlgebra : _root_.CommHopfAlgCat.{u} R :=
  _root_.CommHopfAlgCat.of R
    (MonoidAlgebra R (Multiplicative (ZMod 2)) ⊗[R] detKernelCoordinateHopfAlgebra R n q)

section Points

variable {A : Type w} [CommRing A] [Algebra R A] {B : Type*} [CommRing B] [Algebra R B]

/-- *The points of $`\mu_2 \times \ker(\det)`*: pairs $`(\zeta, g)` of a square root of unity and a
determinant-one matrix preserving $`q_A`. This is the product-points equivalence followed by the
points equivalences of the two factors. -/
noncomputable def muTwoProductPointsMulEquiv (A : Type w) [CommRing A] [Algebra R A] :
    HopfAlgebra.points (R := R) (H := muTwoProductHopfAlgebra R n q) (CommAlgCat.of R A) ≃*
      rootsOfUnity 2 A × detKernelPointsSubgroup R n q A :=
  (AffineGroup.Product.pointsMulEquiv (H₁ := MonoidAlgebra R (Multiplicative (ZMod 2)))
    (H₂ := detKernelCoordinateHopfAlgebra R n q) (A := A)).trans
    (MulEquiv.prodCongr (RootsOfUnityGroup.pointsMulEquiv 2) (detKernelPointsMulEquiv R n q A))

/-- A point of $`\mu_2 \times \ker(\det)` is the pair of the points of its restrictions to the two
factors. -/
theorem muTwoProductPointsMulEquiv_apply
    (p : HopfAlgebra.points (R := R) (H := muTwoProductHopfAlgebra R n q) (CommAlgCat.of R A)) :
    muTwoProductPointsMulEquiv R n q A p =
      (RootsOfUnityGroup.pointsMulEquiv 2
          (AffineGroup.Product.pointsMulEquiv (H₁ := MonoidAlgebra R (Multiplicative (ZMod 2)))
            (H₂ := detKernelCoordinateHopfAlgebra R n q) (A := A) p).1,
        detKernelPointsMulEquiv R n q A
          (AffineGroup.Product.pointsMulEquiv (H₁ := MonoidAlgebra R (Multiplicative (ZMod 2)))
            (H₂ := detKernelCoordinateHopfAlgebra R n q) (A := A) p).2) := by
  rw [muTwoProductPointsMulEquiv, MulEquiv.trans_apply, MulEquiv.prodCongr_apply]

/-- The points equivalence of $`\mu_2 \times \ker(\det)` is natural in the value algebra, on signs.
-/
theorem muTwoProductPointsMulEquiv_mapValue_fst (φ : A →ₐ[R] B)
    (p : HopfAlgebra.points (R := R) (H := muTwoProductHopfAlgebra R n q) (CommAlgCat.of R A)) :
    (muTwoProductPointsMulEquiv R n q B
        (AlgHom.mapValue (H := muTwoProductHopfAlgebra R n q) φ p)).1 =
      restrictRootsOfUnity φ.toMonoidHom 2 (muTwoProductPointsMulEquiv R n q A p).1 := by
  rw [muTwoProductPointsMulEquiv_apply, muTwoProductPointsMulEquiv_apply]
  exact (congrArg (RootsOfUnityGroup.pointsMulEquiv 2)
    (AffineGroup.Product.pointsMulEquiv_mapValue_fst φ p)).trans
      (RootsOfUnityGroup.pointsMulEquiv_mapValue 2 φ _)

/-- The points equivalence of $`\mu_2 \times \ker(\det)` is natural in the value algebra, on
matrices. -/
theorem coe_muTwoProductPointsMulEquiv_mapValue_snd (φ : A →ₐ[R] B)
    (p : HopfAlgebra.points (R := R) (H := muTwoProductHopfAlgebra R n q) (CommAlgCat.of R A)) :
    ((muTwoProductPointsMulEquiv R n q B
        (AlgHom.mapValue (H := muTwoProductHopfAlgebra R n q) φ p)).2 : GL (Fin n) B) =
      Matrix.GeneralLinearGroup.map (φ : A →+* B)
        ((muTwoProductPointsMulEquiv R n q A p).2 : GL (Fin n) A) := by
  rw [muTwoProductPointsMulEquiv_apply, muTwoProductPointsMulEquiv_apply,
    ← coe_detKernelPointsMulEquiv_mapValue]
  exact congrArg (fun x ↦ (detKernelPointsMulEquiv R n q B x : GL (Fin n) B))
    (AffineGroup.Product.pointsMulEquiv_mapValue_snd φ p)

end Points

/-! ### The coordinate morphism of multiplication by signs -/

section CoordinateMap

/-- Multiplication by signs on the points of $`\mu_2 \times \ker(\det)` with values in a fixed
algebra. -/
private noncomputable def scalarMulPointsHom (A : Type w) [CommRing A] [Algebra R A] :
    HopfAlgebra.points (R := R) (H := muTwoProductHopfAlgebra R n q) (CommAlgCat.of R A) →*
      HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R n q) (CommAlgCat.of R A) :=
  (pointsMulEquiv R n q A).symm.toMonoidHom.comp
    ((scalarMulPoints R n q A).comp (muTwoProductPointsMulEquiv R n q A).toMonoidHom)

/-- Under the points identifications, {name}`scalarMulPointsHom` is {name}`scalarMulPoints`. -/
private theorem pointsMulEquiv_scalarMulPointsHom (A : Type w) [CommRing A] [Algebra R A]
    (p : HopfAlgebra.points (R := R) (H := muTwoProductHopfAlgebra R n q) (CommAlgCat.of R A)) :
    pointsMulEquiv R n q A (scalarMulPointsHom R n q A p) =
      scalarMulPoints R n q A (muTwoProductPointsMulEquiv R n q A p) :=
  (pointsMulEquiv R n q A).apply_symm_apply _

/-- Multiplication by signs on Hopf-algebra points commutes with change of the value algebra. -/
private theorem mapValue_scalarMulPointsHom {A : Type w} [CommRing A] [Algebra R A]
    {B : Type*} [CommRing B] [Algebra R B] (φ : A →ₐ[R] B)
    (p : HopfAlgebra.points (R := R) (H := muTwoProductHopfAlgebra R n q) (CommAlgCat.of R A)) :
    AlgHom.mapValue (H := coordinateHopfAlgebra R n q) φ (scalarMulPointsHom R n q A p) =
      scalarMulPointsHom R n q B (AlgHom.mapValue (H := muTwoProductHopfAlgebra R n q) φ p) := by
  have hζ (ζ : rootsOfUnity 2 A) : (restrictRootsOfUnity φ.toMonoidHom 2 ζ : Bˣ) =
      Units.map ((φ : A →+* B) : A →* B) (ζ : Aˣ) :=
    Units.ext (restrictRootsOfUnity_coe_apply φ.toMonoidHom ζ)
  apply (pointsMulEquiv R n q B).injective
  apply Subtype.ext
  rw [coe_pointsMulEquiv_mapValue, pointsMulEquiv_scalarMulPointsHom,
    pointsMulEquiv_scalarMulPointsHom, coe_scalarMulPoints, coe_scalarMulPoints, map_mul,
    Matrix.GeneralLinearGroup.map_scalar, muTwoProductPointsMulEquiv_mapValue_fst,
    coe_muTwoProductPointsMulEquiv_mapValue_snd, hζ]

/-- Multiplication by signs, naturally on the functor of points of $`\mu_2 \times \ker(\det)`. -/
private noncomputable def scalarMulPointsMap :
    HopfAlgebra.pointsFunctor.{u, u, u} (R := R) (H := muTwoProductHopfAlgebra R n q) ⟶
      HopfAlgebra.pointsFunctor (R := R) (H := coordinateHopfAlgebra R n q) where
  app A := GrpCat.ofHom (scalarMulPointsHom R n q A)
  naturality {A B} f := by
    ext p
    -- Evaluate categorical composition before rewriting the functor's action on points.
    change scalarMulPointsHom R n q B ((HopfAlgebra.pointsFunctor.map f) p) =
      (HopfAlgebra.pointsFunctor.map f) (scalarMulPointsHom R n q A p)
    exact (congrArg (scalarMulPointsHom R n q B)
        (HopfAlgebra.pointsFunctor_map_eq_mapValue f p)).trans
      ((mapValue_scalarMulPointsHom R n q f.hom p).symm.trans
        (HopfAlgebra.pointsFunctor_map_eq_mapValue f (scalarMulPointsHom R n q A p)).symm)

/-- *Multiplication by signs, in coordinates.* The morphism of coordinate Hopf algebras
$`O(O(q)) \longrightarrow O(\mu_2 \times \ker(\det))` of the homomorphism
$`\mu_2 \times \ker(\det) \to O(q)`, $`(\zeta, g) \mapsto \zeta \cdot g`, from the product of the
square roots of unity and the determinant-one subgroup scheme of $`O(q)` to $`O(q)`. -/
noncomputable def scalarMulMap : coordinateHopfAlgebra R n q ⟶ muTwoProductHopfAlgebra R n q :=
  CommHopfAlgCat.homOfPointsMap (scalarMulPointsMap R n q)

variable {A : Type w} [CommRing A] [Algebra R A]

/-- *Precomposing a point of $`\mu_2 \times \ker(\det)` with the coordinate morphism multiplies its
matrix by its sign*: the point $`(\zeta, g)` goes to $`\zeta \cdot g`, over a value algebra in any
universe. -/
theorem pointsMulEquiv_toConv_comp_scalarMulMap
    (p : HopfAlgebra.points (R := R) (H := muTwoProductHopfAlgebra R n q) (CommAlgCat.of R A)) :
    pointsMulEquiv R n q A
        (toConv (p.ofConv.comp ((scalarMulMap R n q).hom :
          coordinateHopfAlgebra R n q →ₐ[R] muTwoProductHopfAlgebra R n q))) =
      scalarMulPoints R n q A (muTwoProductPointsMulEquiv R n q A p) := by
  -- Every point is the image of the universal point `AlgHom.id` under its own value map, so the
  -- formula follows from the natural transformation at the universal point.
  have h := CommHopfAlgCat.mapPointsFunctor_homOfPointsMap_app (scalarMulPointsMap R n q)
    (CommAlgCat.of R A) p
  rw [CommHopfAlgCat.Hom.mapPointsFunctor_app_apply] at h
  -- The component of the natural transformation at an algebra is `scalarMulPointsHom`, by its
  -- definition.
  have happ : (scalarMulPointsMap R n q).app
      (CommAlgCat.of R (muTwoProductHopfAlgebra R n q))
      (toConv (AlgHom.id R (muTwoProductHopfAlgebra R n q))) =
      scalarMulPointsHom R n q (muTwoProductHopfAlgebra R n q)
        (toConv (AlgHom.id R (muTwoProductHopfAlgebra R n q))) := rfl
  rw [scalarMulMap, h, happ, mapValue_scalarMulPointsHom, pointsMulEquiv_scalarMulPointsHom,
    AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_id, toConv_ofConv]

variable {R n q}

/-- *In odd rank, $`\mu_2 \times \operatorname{SO}(q) \to O(q)` is an isomorphism of group schemes*
for a nondegenerate quadratic form {lean}`q`, with no assumption on $`2`: the coordinate morphism of
multiplication by signs is an isomorphism of Hopf algebras. -/
theorem isIso_scalarMulMap (hn : Odd n) (hq : IsDiscrNondegenerate q) :
    IsIso (scalarMulMap R n q) := by
  have : IsIso (CommHopfAlgCat.Hom.mapPointsFunctor.{u, u, u} (scalarMulMap R n q)) := by
    rw [scalarMulMap, CommHopfAlgCat.mapPointsFunctor_homOfPointsMap,
      NatTrans.isIso_iff_isIso_app]
    exact fun A ↦ (ConcreteCategory.isIso_iff_bijective _).2
      ((pointsMulEquiv R n q A).symm.bijective.comp
        ((scalarMulPoints_bijective hn hq).comp (muTwoProductPointsMulEquiv R n q A).bijective))
  exact CommHopfAlgCat.isIso_of_isIso_mapPointsFunctor _

/-- *$`O(q) \cong \mu_2 \times \operatorname{SO}(q)` in odd rank*: for {lean}`n` odd and {lean}`q`
nondegenerate, the isomorphism of coordinate Hopf algebras
$`O(O(q)) \cong O(\mu_2 \times \ker(\det))` given by multiplication by signs. -/
noncomputable def scalarMulIso (hn : Odd n) (hq : IsDiscrNondegenerate q) :
    coordinateHopfAlgebra R n q ≅ muTwoProductHopfAlgebra R n q :=
  @asIso _ _ _ _ (scalarMulMap R n q) (isIso_scalarMulMap hn hq)

/-- The isomorphism {name}`scalarMulIso` is the coordinate morphism of multiplication by signs. -/
@[simp]
theorem scalarMulIso_hom (hn : Odd n) (hq : IsDiscrNondegenerate q) :
    (scalarMulIso hn hq).hom = scalarMulMap R n q := by
  rw [scalarMulIso, asIso_hom]

variable {A : Type w} [CommRing A] [Algebra R A]

/-- *Precomposing a point of $`O(q)` with the inverse isomorphism splits it into its determinant and
its determinant-one part*: in odd rank and for a nondegenerate form {lean}`q`, the point {lean}`p`
goes to $`(\det p, \det p \cdot p)`, over a value algebra in any universe. -/
theorem muTwoProductPointsMulEquiv_toConv_comp_scalarMulIso_inv (hn : Odd n)
    (hq : IsDiscrNondegenerate q)
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R n q) (CommAlgCat.of R A)) :
    muTwoProductPointsMulEquiv R n q A
        (toConv (p.ofConv.comp ((scalarMulIso hn hq).inv.hom :
          muTwoProductHopfAlgebra R n q →ₐ[R] coordinateHopfAlgebra R n q))) =
      (scalarMulPointsEquiv hn hq).symm (pointsMulEquiv R n q A p) := by
  have h : toConv ((p.ofConv.comp ((scalarMulIso hn hq).inv.hom :
      muTwoProductHopfAlgebra R n q →ₐ[R] coordinateHopfAlgebra R n q)).comp
        ((scalarMulMap R n q).hom :
          coordinateHopfAlgebra R n q →ₐ[R] muTwoProductHopfAlgebra R n q)) = p := by
    apply WithConv.ofConv_injective
    ext x
    rw [ofConv_toConv, AlgHom.comp_apply, AlgHom.comp_apply, ← scalarMulIso_hom hn hq]
    exact congrArg p.ofConv (_root_.CommHopfAlgCat.inv_hom_apply (scalarMulIso hn hq) x)
  rw [MulEquiv.eq_symm_apply, scalarMulPointsEquiv_apply,
    ← pointsMulEquiv_toConv_comp_scalarMulMap, ofConv_toConv, h]

end CoordinateMap

end TauCeti.QuadraticOrthogonal
