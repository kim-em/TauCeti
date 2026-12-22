/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Quaternion
public import TauCeti.Algebra.CayleyDickson.Basic
public import TauCeti.Algebra.Octonion.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The split octonions as a Cayley–Dickson double

The split octonions {forward_lean}`TauCeti.Octonion R` are built in
{module}`TauCeti.Algebra.Octonion.Basic` as Zorn vector matrices. This file identifies them with the
Cayley–Dickson double $`\operatorname{CayleyDickson}(\mathbb{H}[R,0,1,1])` of a split quaternion
algebra, by an explicit $`R`-linear equivalence that preserves the unit, the product, the
conjugation, the trace and the norm. It is a comparison of nonassociative algebras, so it is bundled
as a linear equivalence together with its multiplicativity, the form consumed by
{name (scope := "TauCeti.Algebra.Lie.Derivation.Basic")}`TauCeti.derivationLieAlgebraCongr`.

## The split quaternions

In the quaternion algebra $`\mathbb{H}[R,0,1,1]` the generators satisfy $`i \cdot i = i`,
$`j \cdot j = 1` and $`k = i \cdot j`. Over every commutative ring it is the matrix algebra
$`M_2(R)`, through

$`q \mapsto [[\operatorname{re}(q) + \operatorname{imI}(q), \operatorname{imJ}(q) + \operatorname{imK}(q)], [\operatorname{imJ}(q), \operatorname{re}(q)]]`,

which sends $`i` to the matrix unit $`E_{11}`, $`j` to $`E_{12} + E_{21}` and $`k` to $`E_{12}`. Its
conjugation
$`\operatorname{star}(q) = \langle \operatorname{re}(q) + \operatorname{imI}(q), -\operatorname{imI}(q), -\operatorname{imJ}(q), -\operatorname{imK}(q)\rangle`
is then the adjugate, its norm $`q \cdot \operatorname{star}(q)` is the determinant
$`(\operatorname{re}(q) + \operatorname{imI}(q)) \cdot \operatorname{re}(q) - \operatorname{imJ}(q) \cdot (\operatorname{imJ}(q) + \operatorname{imK}(q))`,
and its trace $`q + \operatorname{star}(q)` is
$`2 \cdot \operatorname{re}(q) + \operatorname{imI}(q)`. Unlike the more familiar
$`\mathbb{H}[R,1,0,1]`, this normalization needs no hypothesis on $`2`, which is why it is used
here: the comparison below holds over every commutative ring, as the Zorn model does.

## The comparison

Inside the Zorn vector matrices, the matrices $`[[a, (s, 0, 0)], [(t, 0, 0), b]]` form a copy of
$`M_2(R)`, compatibly with conjugation, and the element
$`\mathcal{l} = [[0, (0, 1, 0)], [(0, -1, 0), 0]]` is orthogonal to it with
$`\mathcal{l} \cdot \mathcal{l} = -1`. The doubling
$`\langle x, y\rangle \mapsto x + y \cdot \mathcal{l}` along $`\mathcal{l}` is the equivalence
{forward}`TauCeti.Octonion.cayleyDicksonEquiv`; in coordinates, $`\langle x, y\rangle` goes to the
Zorn vector matrix with diagonal entries $`\operatorname{re}(x) + \operatorname{imI}(x)` and
$`\operatorname{re}(x)` and vector entries

$`v = (\operatorname{imJ}(x) + \operatorname{imK}(x), \operatorname{re}(y) + \operatorname{imI}(y), \operatorname{imJ}(y))`,
$`w = (\operatorname{imJ}(x), -\operatorname{re}(y), \operatorname{imJ}(y) + \operatorname{imK}(y))`.

## Main definitions

* {forward}`TauCeti.Octonion.cayleyDicksonEquiv`: the linear equivalence from
  {name}`TauCeti.CayleyDickson` of $`\mathbb{H}[R,0,1,1]` to {forward}`TauCeti.Octonion` $`R`, which
  is $`R`-linear.

## Main results

* {forward}`TauCeti.Octonion.cayleyDicksonEquiv_one` and
  {forward}`TauCeti.Octonion.cayleyDicksonEquiv_mul`: it is unital and multiplicative, with
  {forward}`TauCeti.Octonion.cayleyDicksonEquiv_symm_one` and
  {forward}`TauCeti.Octonion.cayleyDicksonEquiv_symm_mul` for its inverse.
* {forward}`TauCeti.Octonion.cayleyDicksonEquiv_star` and
  {forward}`TauCeti.Octonion.cayleyDicksonEquiv_symm_conj`: it carries the involution of the double
  to octonion conjugation.
* {forward}`TauCeti.Octonion.trace_cayleyDicksonEquiv` and
  {forward}`TauCeti.Octonion.norm_cayleyDicksonEquiv`: it carries the trace of the double, the trace
  of its first quaternion coordinate, and the norm of the double, the sum of the norms of its two
  quaternion coordinates, to the octonion trace and norm.

## References

* T. A. Springer and F. D. Veldkamp, _Octonions, Jordan Algebras and Exceptional Groups_,
  Springer (2000), §1.5 (the doubling process) and §1.8 (the split octonions and Zorn's vector
  matrices).
* J. C. Baez, _The octonions_, Bull. Amer. Math. Soc. *39* (2002), 145–205, §2.2.
-/

public section

namespace TauCeti.Octonion

open Matrix Quaternion

variable (R : Type*) [CommRing R]

/-- *The split octonions as a Cayley–Dickson double*: the {lean}`R`-linear equivalence between the
Cayley–Dickson double of the split quaternion algebra $`\mathbb{H}[R,0,1,1]` and the Zorn vector
matrices, sending $`\langle x, y\rangle` to $`x + y \cdot \mathcal{l}` for the copy of
$`\mathbb{H}[R,0,1,1] \cong M_2(R)` on the diagonal and first vector coordinates and the doubling
element $`\mathcal{l} = [[0, (0, 1, 0)], [(0, -1, 0), 0]]`, the image of $`\langle0, 1\rangle`. It
preserves the unit, the product, the conjugation, the trace and the norm
({forward}`TauCeti.Octonion.cayleyDicksonEquiv_one`,
{forward}`TauCeti.Octonion.cayleyDicksonEquiv_mul`,
{forward}`TauCeti.Octonion.cayleyDicksonEquiv_star`,
{forward}`TauCeti.Octonion.trace_cayleyDicksonEquiv`,
{forward}`TauCeti.Octonion.norm_cayleyDicksonEquiv`). -/
def cayleyDicksonEquiv : CayleyDickson ℍ[R,0,1,1] ≃ₗ[R] Octonion R where
  toFun x := ⟨x.fst.re + x.fst.imI, x.fst.re, ![x.fst.imJ + x.fst.imK, x.snd.re + x.snd.imI,
    x.snd.imJ], ![x.fst.imJ, -x.snd.re, x.snd.imJ + x.snd.imK]⟩
  invFun z :=
    ⟨⟨z.b, z.a - z.b, z.w 0, z.v 0 - z.w 0⟩, ⟨-z.w 1, z.v 1 + z.w 1, z.v 2, z.w 2 - z.v 2⟩⟩
  map_add' x y := by
    ext i
    · simp only [Octonion.add_a, CayleyDickson.add_fst, QuaternionAlgebra.re_add,
        QuaternionAlgebra.imI_add]
      ring
    · simp
    · fin_cases i <;> simp <;> ring
    · fin_cases i <;> simp <;> ring
  map_smul' r x := by
    ext i
    · simp [mul_add]
    · simp
    · fin_cases i <;> simp [mul_add]
    · fin_cases i <;> simp [mul_add]
  left_inv x := by
    ext <;> simp
  right_inv z := by
    ext i
    · simp
    · simp
    · fin_cases i <;> simp
    · fin_cases i <;> simp

variable {R}

@[simp]
theorem cayleyDicksonEquiv_apply_a (x : CayleyDickson ℍ[R,0,1,1]) :
    (cayleyDicksonEquiv R x).a = x.fst.re + x.fst.imI :=
  (rfl)

@[simp]
theorem cayleyDicksonEquiv_apply_b (x : CayleyDickson ℍ[R,0,1,1]) :
    (cayleyDicksonEquiv R x).b = x.fst.re :=
  (rfl)

@[simp]
theorem cayleyDicksonEquiv_apply_v (x : CayleyDickson ℍ[R,0,1,1]) :
    (cayleyDicksonEquiv R x).v = ![x.fst.imJ + x.fst.imK, x.snd.re + x.snd.imI, x.snd.imJ] :=
  (rfl)

@[simp]
theorem cayleyDicksonEquiv_apply_w (x : CayleyDickson ℍ[R,0,1,1]) :
    (cayleyDicksonEquiv R x).w = ![x.fst.imJ, -x.snd.re, x.snd.imJ + x.snd.imK] :=
  (rfl)

@[simp]
theorem cayleyDicksonEquiv_symm_apply_fst (z : Octonion R) :
    ((cayleyDicksonEquiv R).symm z).fst = ⟨z.b, z.a - z.b, z.w 0, z.v 0 - z.w 0⟩ :=
  (rfl)

@[simp]
theorem cayleyDicksonEquiv_symm_apply_snd (z : Octonion R) :
    ((cayleyDicksonEquiv R).symm z).snd = ⟨-z.w 1, z.v 1 + z.w 1, z.v 2, z.w 2 - z.v 2⟩ :=
  (rfl)

/-- The comparison sends the unit of the double to the unit of the split octonions. -/
@[simp]
theorem cayleyDicksonEquiv_one : cayleyDicksonEquiv R 1 = 1 := by
  ext i
  · simp
  · simp
  · fin_cases i <;> simp
  · fin_cases i <;> simp

/-- *The comparison is multiplicative*: the Cayley–Dickson product
$`\langle a, b\rangle \cdot \langle c, d\rangle = \langle a \cdot c - \operatorname{star}(d) \cdot b, d \cdot a + b \cdot \operatorname{star}(c)\rangle`
goes to the Zorn vector-matrix product. -/
@[simp]
theorem cayleyDicksonEquiv_mul (x y : CayleyDickson ℍ[R,0,1,1]) :
    cayleyDicksonEquiv R (x * y) = cayleyDicksonEquiv R x * cayleyDicksonEquiv R y := by
  ext i
  · simp [dotProduct, Fin.sum_univ_three]
    ring
  · simp [dotProduct, Fin.sum_univ_three]
    ring
  · fin_cases i <;> simp [cross_apply] <;> ring
  · fin_cases i <;> simp [cross_apply] <;> ring

/-- The inverse comparison is multiplicative as well. -/
@[simp]
theorem cayleyDicksonEquiv_symm_mul (z z' : Octonion R) :
    (cayleyDicksonEquiv R).symm (z * z') =
      (cayleyDicksonEquiv R).symm z * (cayleyDicksonEquiv R).symm z' :=
  (cayleyDicksonEquiv R).injective <| by simp [cayleyDicksonEquiv_mul]

/-- The comparison carries the involution
{lean}`∀ (a b : ℍ[R,0,1,1]), star (⟨a, b⟩ : CayleyDickson ℍ[R,0,1,1]) = ⟨star a, -b⟩` of the double
to octonion conjugation. -/
@[simp]
theorem cayleyDicksonEquiv_star (x : CayleyDickson ℍ[R,0,1,1]) :
    cayleyDicksonEquiv R (star x) = conj (cayleyDicksonEquiv R x) := by
  ext i
  · simp
  · simp
  · fin_cases i <;> simp [add_comm]
  · fin_cases i <;> simp [add_comm]

/-- The inverse comparison sends the unit of the split octonions to the unit of the double. -/
@[simp]
theorem cayleyDicksonEquiv_symm_one : (cayleyDicksonEquiv R).symm 1 = 1 :=
  (cayleyDicksonEquiv R).symm_apply_eq.mpr cayleyDicksonEquiv_one.symm

/-- The inverse comparison carries octonion conjugation to the involution of the double. -/
@[simp]
theorem cayleyDicksonEquiv_symm_conj (z : Octonion R) :
    (cayleyDicksonEquiv R).symm (conj z) = star ((cayleyDicksonEquiv R).symm z) :=
  (cayleyDicksonEquiv R).symm_apply_eq.mpr <| by simp

/-- The trace of {lean}`cayleyDicksonEquiv R x` is the trace {lean}`2 * x.fst.re + x.fst.imI` of the
first coordinate, the scalar {lean}`x + star x` of the double. -/
theorem trace_cayleyDicksonEquiv (x : CayleyDickson ℍ[R,0,1,1]) :
    trace (cayleyDicksonEquiv R x) = 2 * x.fst.re + x.fst.imI := by
  simp only [trace_apply, cayleyDicksonEquiv_apply_a, cayleyDicksonEquiv_apply_b]
  ring

/-- The norm of {lean}`cayleyDicksonEquiv R x` is the sum of the norms of the two quaternion
coordinates, the scalar {lean}`x * star x` of the double. -/
@[simp]
theorem norm_cayleyDicksonEquiv (x : CayleyDickson ℍ[R,0,1,1]) :
    norm (cayleyDicksonEquiv R x) = (x.fst * star x.fst).re + (x.snd * star x.snd).re := by
  simp [norm_def, dotProduct, Fin.sum_univ_three]
  ring

end TauCeti.Octonion
