/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- `Subgroup.centralizer` occurs in the statements below, and
-- `TauCeti.mem_centralizer_singleton_iff_commute_val` reads membership in it on matrices.
public import TauCeti.Algebra.Group.Subgroup.Centralizer
-- `TauCeti.commute_fin_two_iff` is the engine of the centralizer computations below.
public import TauCeti.LinearAlgebra.Matrix.Commute
-- `ConjClasses.carrier` occurs in the statements below, `ConjClasses.ncard_carrier_mk`
-- is what turns a centralizer order into a class size, and
-- `ConjClasses.ncard_carrier_mk_of_mem_center` is what does it for a central element.
public import TauCeti.Algebra.Group.Conj
-- `Matrix.GeneralLinearGroup.diagonal` and `TauCeti.diagonalTorus` occur in the statements below.
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
-- `TauCeti.GL2NonSplitTorus` occurs in the statements below.
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.NonSplitTorus.Basic
-- `TauCeti.jordanGL` and `TauCeti.GL2ScalarUnipotent` occur in the statements below.
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ScalarUnipotent
-- Non-public: the order of `GL (Fin 2) F` over a finite field is used only inside the counting
-- proofs, so downstream importers do not pay for it.
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import TauCeti.GroupTheory.Index.Basic
import TauCeti.LinearAlgebra.Matrix.Diagonal
-- Non-public: `Algebra.leftMulMatrix_algebraMap` is used only inside a proof.
import TauCeti.LinearAlgebra.Matrix.ToLin

/-!
# Centralizers of the regular elements of $`\operatorname{GL}_2`

A $`2 \times 2` matrix over a field is *regular* as soon as it is not scalar: it is then cyclic
(nonderogatory), and the matrices commuting with it are exactly the polynomials in it, the
two-dimensional algebra $`F[M]`. That is {name}`TauCeti.commute_fin_two_iff`, from
{module}`TauCeti.LinearAlgebra.Matrix.Commute`, and it is what organizes this file.

Two consequences organize the conjugacy classes of $`\operatorname{GL}_2(F)`. First, the commutant
of a non-scalar matrix is commutative, so the centralizer of a non-central element of
$`\operatorname{GL}_2(F)` is an *abelian* subgroup
({forward}`TauCeti.isMulCommutative_centralizer_of_notMem_range_scalar`, which holds more generally
over any commutative ring without zero divisors). Second, when a regular element generates a maximal
commutative subalgebra of {forward_lean}`Matrix (Fin 2) (Fin 2) F` — a split one, $`F \times F`, or
a quadratic field extension $`E/F` — its centralizer is that subalgebra's unit group:

* the _split_ case, an invertible diagonal matrix with distinct diagonal entries: its centralizer is
  the split torus {name}`TauCeti.diagonalTorus` $`F` $`2` of all invertible diagonal matrices
  ({forward}`TauCeti.centralizer_diagGL`), of order $`(q - 1)^2`, so its conjugacy class has
  $`q(q + 1)` elements;
* the _non-split_ case, an element of {name}`TauCeti.GL2NonSplitTorus` — the unit group of a
  quadratic field extension $`E/F` — that does not come from $`F`: its centralizer is that whole
  group ({forward}`TauCeti.GL2NonSplitTorus.centralizer_gl2NonSplitTorusHom`), of order $`q^2 - 1`,
  so its conjugacy class has $`q(q - 1)` elements.

The non-semisimple case below needs no commutant: two entry equations do the work. It is the
non-split case, and the abelianness of a general non-central centralizer, that consume
{name}`TauCeti.commute_fin_two_iff`.

Over a finite field — more generally whenever $`E/F` is separable — both elements are *regular
semisimple* and both centralizers are the *maximal torus* containing the element, split in the first
case and elliptic in the second. Those words are used only under that hypothesis: over an imperfect
field of characteristic two a purely inseparable quadratic extension $`E/F` satisfies the hypotheses
of {forward}`TauCeti.GL2NonSplitTorus.centralizer_gl2NonSplitTorusHom`, and there multiplication by
an element of $`E \setminus F` is not semisimple and $`E^x` is not a torus; the general statement is
proved and read as a centralizer computation for a quadratic extension, with no semisimplicity
claimed. The counting results all assume $`F` finite, where the torus language is unconditionally
correct.

Both computations are stated for a normal form — a diagonal matrix, and an element of the non-split
torus in the basis {name}`TauCeti.nonSplitTorusBasis` — rather than for an arbitrary regular
semisimple element.
{name (scope := "TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.NormalForm")}`TauCeti.exists_isConj_normalForm`
of {module -checked}`TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.NormalForm` exhausts
$`\operatorname{GL}_2(\mathbb{F}_q)` by four named normal forms, of which these two are the regular
semisimple ones — the central scalar family is semisimple too, but not regular. That a _regular
semisimple_ element falls into one of those two rather than into the scalar or the Jordan family,
and that a centralizer transports along a conjugation, are not proved here.

The third regular family is also here. A *non-semisimple* element is a Jordan block
{name}`TauCeti.jordanGL` applied to $`a` and $`b`, the matrix
$`\begin{pmatrix} a & b \\ 0 & a \end{pmatrix}` with $`b \ne 0`; it is again regular
({name}`TauCeti.notMem_range_scalar_jordanGL`), and its centralizer is the scalar-unipotent subgroup
{forward_lean}`TauCeti.GL2ScalarUnipotent F` of all {forward_lean}`!![x, y; 0, x]`
({forward}`TauCeti.centralizer_jordanGL`), of order $`q(q - 1)`, so its conjugacy class has
$`q^2 - 1` elements. That subgroup is the product $`Z U` of the centre with the unipotent radical of
the Borel subgroup, so it is $`G_m \times G_a` and not a torus — which is precisely what
distinguishes this family from the two semisimple ones.

The fourth family, the *central* one, is the non-regular case this file's title excludes: a scalar
matrix is central in $`\operatorname{GL}(n, R)` for any index type and any commutative semiring, so
its centralizer is everything and its class is a single point. The centralizer half is proved at
that generality in {module}`TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic`
({name}`TauCeti.centralizer_scalar`); the class size, {forward}`TauCeti.ncard_carrier_mk_scalar`, is
here with the other three.

Together the four families give the class sizes $`1`, $`q(q + 1)`, $`q(q - 1)` and $`q^2 - 1`. These
are the sizes of the individual classes, not the numbers of classes in each family: the
non-semisimple family, for instance, has one class for each of the $`q - 1` possible eigenvalues.
That every element of $`\operatorname{GL}_2(\mathbb{F}_q)` is conjugate to one of the four normal
forms, and with it any enumeration of the classes themselves, is not proved here.

The class sizes are read off the centralizer orders by orbit-stabilizer
({name}`ConjClasses.ncard_carrier_mk`), together with {name}`TauCeti.natCard_GL_fin_two`, which
gives $`|\operatorname{GL}_2(\mathbb{F}_q)| = (q - 1)^2 q (q + 1)`.

## Main results

* {forward}`TauCeti.isMulCommutative_centralizer_of_notMem_range_scalar`: the centralizer of a
  non-central element of $`\operatorname{GL}(\operatorname{Fin}(2), R)` is abelian, over any
  commutative ring $`R` without zero divisors.
* {forward}`TauCeti.centralizer_diagGL`, {forward}`TauCeti.natCard_centralizer_diagGL`,
  {forward}`TauCeti.ncard_carrier_mk_diagGL`: the centralizer of an invertible diagonal matrix with
  distinct entries is the split torus, of order $`(q - 1)^2`, and its conjugacy class has
  $`q(q + 1)` elements.
* {forward}`TauCeti.GL2NonSplitTorus.centralizer_gl2NonSplitTorusHom`,
  {forward}`TauCeti.GL2NonSplitTorus.natCard_centralizer_gl2NonSplitTorusHom`,
  {forward}`TauCeti.GL2NonSplitTorus.ncard_carrier_mk_gl2NonSplitTorusHom`: the centralizer of an
  element of the non-split torus not coming from $`F` — an elliptic element, over a finite field —
  is that whole torus, of order $`q^2 - 1`, and its conjugacy class has $`q(q - 1)` elements.
* {forward}`TauCeti.centralizer_jordanGL`, {forward}`TauCeti.natCard_centralizer_jordanGL`,
  {forward}`TauCeti.ncard_carrier_mk_jordanGL`: the centralizer of a Jordan block
  {forward_lean}`!![a, b; 0, a]` with $`b \ne 0` — a non-semisimple element — is the
  scalar-unipotent subgroup, of order $`q(q - 1)`, and its conjugacy class has $`q^2 - 1` elements.
* {forward}`TauCeti.ncard_carrier_mk_scalar`: the conjugacy class of a scalar matrix is a single
  point.

## References

* C. Bonnafé, _Representations of $`\operatorname{SL}_2(\mathbb{F}_q)`_ (2011), Chapter 1.
* W. Fulton and J. Harris, _Representation Theory: A First Course_ (1991), Lecture 5.2.
-/

public section

open Matrix

namespace TauCeti

section GeneralLinearGroup

variable {R : Type*} [CommRing R] [NoZeroDivisors R] {g : GL (Fin 2) R}

/-- A non-central element of {lean}`GL (Fin 2) R` is one whose matrix is not scalar; the matrices
commuting with it then commute with each other ({name}`TauCeti.commute_of_commute_fin_two`), so its
centralizer is an *abelian* subgroup. No field is needed: the statement holds over any
commutative ring without zero divisors, such as $`\mathbb{Z}`.

Over a field this is the prerequisite for the centralizers computed below being tori: an abelian
overgroup of the torus can be no larger than it. -/
theorem isMulCommutative_centralizer_of_notMem_range_scalar
    (hg : (g : Matrix (Fin 2) (Fin 2) R) ∉ Set.range (Matrix.scalar (Fin 2))) :
    IsMulCommutative ↥(Subgroup.centralizer {g}) :=
  ⟨⟨fun x y => Subtype.ext (Commute.units_val_iff.mp (commute_of_commute_fin_two hg
    (mem_centralizer_singleton_iff_commute_val.mp x.property)
    (mem_centralizer_singleton_iff_commute_val.mp y.property))).eq⟩⟩

end GeneralLinearGroup

section SplitTorus

section CommSemiring

variable {k : Type*} [CommSemiring k] [IsLeftCancelMulZero k] {t : Fin 2 → kˣ}

/-- *The centralizer of an invertible diagonal matrix with distinct entries.* Over a commutative
semiring with left cancellation by nonzero elements, the centralizer is exactly the
diagonal torus {lean}`TauCeti.diagonalTorus k 2` of all invertible diagonal matrices.

Over a field this is *the centralizer of a split regular semisimple element of
$`\operatorname{GL}_2`*: a diagonal matrix with distinct entries is then regular semisimple,
{lean}`TauCeti.diagonalTorus k 2` is the split maximal torus, and the theorem says that the
centralizer of the element is the maximal torus containing it. -/
theorem centralizer_diagGL (ht : t 0 ≠ t 1) :
    Subgroup.centralizer {GeneralLinearGroup.diagonal t} = diagonalTorus k 2 := by
  apply centralizer_diagGL_of_injective
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

end CommSemiring

variable {F : Type*} [Field F] {t : Fin 2 → Fˣ}

/-- *The order of the centralizer of a split regular semisimple element*: over a field with $`q`
elements the split torus has $`(q - 1)^2` elements, one invertible scalar per diagonal entry.  No
finiteness is assumed: over an infinite field both sides vanish. -/
theorem natCard_centralizer_diagGL (ht : t 0 ≠ t 1) :
    Nat.card (Subgroup.centralizer {GeneralLinearGroup.diagonal t}) = (Nat.card F - 1) ^ 2 := by
  rw [centralizer_diagGL ht, natCard_diagonalTorus]

end SplitTorus

section Counting

variable {F : Type*} [Field F] [Fintype F]

/-- The factor the split class-size computation cancels by is positive: $`(q - 1)^2 > 0` for a field
with $`q > 1` elements. -/
private theorem card_sub_one_sq_pos : 0 < (Fintype.card F - 1) ^ 2 :=
  pow_pos (Nat.sub_pos_of_lt Fintype.one_lt_card) 2

/-- The factor the elliptic class-size computation cancels by is positive: $`q^2 - 1 > 0` for a
field with $`q > 1` elements. -/
private theorem card_sq_sub_one_pos : 0 < Fintype.card F ^ 2 - 1 :=
  Nat.sub_pos_of_lt (Nat.one_lt_pow two_ne_zero Fintype.one_lt_card)

/-- The factor the non-semisimple class-size computation cancels by is positive: $`(q - 1) q > 0`
for a field with $`q > 1` elements. -/
private theorem card_sub_one_mul_card_pos : 0 < (Fintype.card F - 1) * Fintype.card F :=
  Nat.mul_pos (Nat.sub_pos_of_lt Fintype.one_lt_card) Fintype.card_pos

/-- *The size of a split regular semisimple conjugacy class of
$`\operatorname{GL}_2(\mathbb{F}_q)`*: it is $`q (q + 1) = [\operatorname{GL}_2(\mathbb{F}_q) : T]`
for the split torus $`T`. -/
theorem ncard_carrier_mk_diagGL {t : Fin 2 → Fˣ} (ht : t 0 ≠ t 1) :
    (ConjClasses.mk (GeneralLinearGroup.diagonal t)).carrier.ncard = Fintype.card F *
        (Fintype.card F + 1) := by
  rw [ConjClasses.ncard_carrier_mk]
  refine index_eq_of_natCard_eq_mul card_sub_one_sq_pos ?_
    ((natCard_GL_fin_two F).trans (by rw [Nat.card_eq_fintype_card]))
  rw [natCard_centralizer_diagGL ht, Nat.card_eq_fintype_card]

end Counting

namespace GL2NonSplitTorus

variable {F : Type*} [Field F] {E : Type*} [Field E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] {x : Eˣ}

/-- *The centralizer of an element of $`\operatorname{GL}_2` coming from a quadratic field
extension.* An element of {lean}`TauCeti.GL2NonSplitTorus F E`, the unit group of a quadratic
extension $`E/F` acting on {lean}`E` by multiplication, that does not come from {lean}`F` has that
whole group as its centralizer.

When $`E/F` is separable — always so over a finite field — such an element is elliptic regular
semisimple and {lean}`TauCeti.GL2NonSplitTorus F E` is the maximal torus containing it. Together
with {name}`TauCeti.centralizer_diagGL` this computes the centralizer of each of the two standard
regular semisimple normal forms of $`\operatorname{GL}_2`, split and elliptic; that every regular
semisimple element is conjugate to one of them, and that a centralizer transports along such a
conjugation, are not proved here. Separability is not needed below: for a purely inseparable $`E/F`
in characteristic two the statement computes the centralizer of an element that is _not_ semisimple,
and $`E^x` is then not a torus. -/
theorem centralizer_gl2NonSplitTorusHom (hx : (x : E) ∉ Set.range (algebraMap F E)) :
    Subgroup.centralizer {GL2NonSplitTorusHom F E x} = GL2NonSplitTorus F E := by
  ext h
  rw [mem_centralizer_singleton_iff_commute_val, mem_iff]
  constructor
  · intro hcomm
    obtain ⟨a, b, hab⟩ :=
      (commute_fin_two_iff (notMem_range_scalar_gl2NonSplitTorusHom hx)).mp hcomm
    -- The commuting matrix is multiplication by `a + b x`, which is nonzero as it is invertible.
    have hmat : (h : Matrix (Fin 2) (Fin 2) F) = Algebra.leftMulMatrix (nonSplitTorusBasis F E)
        (algebraMap F E a + b • (x : E)) := by
      rw [map_add, map_smul, Algebra.leftMulMatrix_algebraMap, ← coe_gl2NonSplitTorusHom]
      exact hab
    have hy0 : algebraMap F E a + b • (x : E) ≠ 0 := by
      intro h0
      refine (Matrix.GeneralLinearGroup.det h).isUnit.ne_zero ?_
      rw [Matrix.GeneralLinearGroup.val_det_apply, hmat, h0, map_zero]
      exact Matrix.det_zero
    exact ⟨Units.mk0 _ hy0, Units.ext (by rw [coe_gl2NonSplitTorusHom, Units.val_mk0, hmat])⟩
  · rintro ⟨z, rfl⟩
    exact Commute.units_val_iff.mpr ((Commute.all x z).map (GL2NonSplitTorusHom F E))

/-- *The order of the centralizer of an element of $`\operatorname{GL}_2` coming from a quadratic
extension*: the centralizer is {lean}`TauCeti.GL2NonSplitTorus F E`, a copy of $`E^x`, so over a
field with $`q` elements it has $`q^2 - 1` elements. As for
{name}`TauCeti.GL2NonSplitTorus.natCard_eq`, no finiteness is assumed: over an infinite {lean}`F`
both sides are $`0`. When $`E/F` is separable — always so over a finite field — this is the order of
the elliptic maximal torus containing the element; nothing here needs that hypothesis. -/
theorem natCard_centralizer_gl2NonSplitTorusHom (hx : (x : E) ∉ Set.range (algebraMap F E)) :
    Nat.card (Subgroup.centralizer {GL2NonSplitTorusHom F E x}) = Nat.card F ^ 2 - 1 := by
  rw [centralizer_gl2NonSplitTorusHom hx, natCard_eq]

/-- *The size of an elliptic conjugacy class of $`\operatorname{GL}_2(\mathbb{F}_q)`*: it is
$`q (q - 1) = [\operatorname{GL}_2(\mathbb{F}_q) : T]` for the non-split torus $`T`. -/
theorem ncard_carrier_mk_gl2NonSplitTorusHom [Fintype F]
    (hx : (x : E) ∉ Set.range (algebraMap F E)) :
    (ConjClasses.mk (GL2NonSplitTorusHom F E x)).carrier.ncard =
      Fintype.card F * (Fintype.card F - 1) := by
  rw [ConjClasses.ncard_carrier_mk]
  refine index_eq_of_natCard_eq_mul card_sq_sub_one_pos ?_
    ((natCard_GL_fin_two_eq_sq_sub_one_mul F).trans (by rw [Nat.card_eq_fintype_card]))
  rw [natCard_centralizer_gl2NonSplitTorusHom hx, Nat.card_eq_fintype_card]

end GL2NonSplitTorus

section NonSemisimple

section CommRing

variable {R : Type*} [CommRing R] {a : Rˣ} {b : R}

/-- *The centralizer of a Jordan block with regular off-diagonal entry.* Over any commutative ring,
the centralizer of {name}`TauCeti.jordanGL` applied to $`a` and $`b`, the matrix
$`\begin{pmatrix} a & b \\ 0 & a \end{pmatrix}` with {lean}`b` left-regular — over a field, any
$`b \ne 0` — is the scalar-unipotent subgroup {lean}`TauCeti.GL2ScalarUnipotent R` of the matrices
{forward_lean}`!![x, y; 0, x]`.

Like the split case this needs no commutant, and for the same reason: only the two entry equations
$`b \cdot g_{10} = b \cdot 0` and $`b \cdot g_{11} = b \cdot g_{00}` of $`M g = g M` are used, and
cancelling {lean}`b` from them is what solves them — no division and no hypothesis on the other
elements of {lean}`R`, so left-regularity of {lean}`b` alone is enough, and a field is asked for
only by the counting below. That the diagonal entry so obtained is a unit is read off the
determinant $`g_{00}^2`. The reverse inclusion is the commutativity of
{lean}`TauCeti.GL2ScalarUnipotent R`.

Over a field this is the centralizer of a *non-semisimple* element, and unlike the split and
elliptic cases it is *not* a torus: it is the product $`Z U` of the centre with the unipotent
radical of the Borel subgroup, $`G_m \times G_a` rather than $`G_m \times G_m`, which is exactly the
failure of $`M` to be semisimple. As with the two semisimple normal forms, that every non-semisimple
element of $`\operatorname{GL}_2(\mathbb{F}_q)` is conjugate to a Jordan block, and that a
centralizer transports along such a conjugation, are not proved here. -/
theorem centralizer_jordanGL (hb : IsLeftRegular b) :
    Subgroup.centralizer {jordanGL a b} = GL2ScalarUnipotent R := by
  ext h
  rw [mem_centralizer_singleton_iff_commute_val, mem_gl2ScalarUnipotent_iff]
  constructor
  · intro hcomm
    have hmul := hcomm.eq
    rw [coe_jordanGL] at hmul
    -- The `(0, 0)` entry of `M g = g M` reads `b · g₁₀ = b · 0`, and the `(0, 1)` entry
    -- `b · g₁₁ = b · g₀₀`; cancelling `b` leaves `g` upper triangular with equal diagonal entries.
    have h10 : (h : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 := by
      have e00 : (a : R) * (h : Matrix (Fin 2) (Fin 2) R) 0 0
          + b * (h : Matrix (Fin 2) (Fin 2) R) 1 0
          = (h : Matrix (Fin 2) (Fin 2) R) 0 0 * (a : R) := by
        simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun₂ hmul 0 0
      have hcancel : b * (h : Matrix (Fin 2) (Fin 2) R) 1 0 = b * 0 := by linear_combination e00
      exact hb hcancel
    have h11 : (h : Matrix (Fin 2) (Fin 2) R) 1 1 = (h : Matrix (Fin 2) (Fin 2) R) 0 0 := by
      have e01 : (a : R) * (h : Matrix (Fin 2) (Fin 2) R) 0 1
          + b * (h : Matrix (Fin 2) (Fin 2) R) 1 1
          = (h : Matrix (Fin 2) (Fin 2) R) 0 0 * b
            + (h : Matrix (Fin 2) (Fin 2) R) 0 1 * (a : R) := by
        simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun₂ hmul 0 1
      have hcancel : b * (h : Matrix (Fin 2) (Fin 2) R) 1 1
          = b * (h : Matrix (Fin 2) (Fin 2) R) 0 0 := by linear_combination e01
      exact hb hcancel
    -- The determinant is then `g₀₀²`, so the repeated diagonal entry is a unit.
    have hu : IsUnit ((h : Matrix (Fin 2) (Fin 2) R) 0 0) := by
      refine isUnit_of_mul_isUnit_left (y := (h : Matrix (Fin 2) (Fin 2) R) 0 0) ?_
      have hdet : (h : Matrix (Fin 2) (Fin 2) R).det
          = (h : Matrix (Fin 2) (Fin 2) R) 0 0 * (h : Matrix (Fin 2) (Fin 2) R) 0 0 := by
        rw [Matrix.det_fin_two, h10, h11]
        ring
      rw [← hdet, ← Matrix.GeneralLinearGroup.val_det_apply]
      exact (Matrix.GeneralLinearGroup.det h).isUnit
    refine ⟨hu.unit, (h : Matrix (Fin 2) (Fin 2) R) 0 1, Units.ext ?_⟩
    rw [coe_jordanGL, IsUnit.unit_spec]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h10, h11]
  · rintro ⟨x, y, rfl⟩
    -- Conversely both blocks lie in `Z U`, which is abelian, so they commute already there.
    exact Commute.units_val (setLike_mul_comm
      (jordanGL_mem_gl2ScalarUnipotent a b) (jordanGL_mem_gl2ScalarUnipotent x y))

end CommRing

variable {F : Type*} [Field F] {a : Fˣ} {b : F}

/-- *The order of the centralizer of a regular non-semisimple element of $`\operatorname{GL}_2`*:
the centralizer is {lean}`TauCeti.GL2ScalarUnipotent F`, a copy of $`F^x \times (F, +)`, so over a
field with $`q` elements it has $`(q - 1) q` elements. As in the two semisimple cases no finiteness
is assumed: over an infinite field both sides are $`0`. -/
theorem natCard_centralizer_jordanGL (hb : b ≠ 0) :
    Nat.card (Subgroup.centralizer {jordanGL a b}) = (Nat.card F - 1) * Nat.card F := by
  rw [centralizer_jordanGL (IsRegular.of_ne_zero hb).left, natCard_gl2ScalarUnipotent]

/-- *The size of a non-semisimple conjugacy class of $`\operatorname{GL}_2(\mathbb{F}_q)`*: it is
$`q^2 - 1 = [\operatorname{GL}_2(\mathbb{F}_q) : Z U]`.

This is the last of the four class sizes: a central class has $`1` element, a split semisimple class
$`q(q + 1)`, an elliptic class $`q(q - 1)`, and a non-semisimple class $`q^2 - 1`. -/
theorem ncard_carrier_mk_jordanGL [Fintype F] (hb : b ≠ 0) :
    (ConjClasses.mk (jordanGL a b)).carrier.ncard = Fintype.card F ^ 2 - 1 := by
  rw [ConjClasses.ncard_carrier_mk]
  refine index_eq_of_natCard_eq_mul (card_sub_one_mul_card_pos (F := F)) ?_ ?_
  · rw [natCard_centralizer_jordanGL hb, Nat.card_eq_fintype_card]
  · rw [natCard_GL_fin_two_eq_sq_sub_one_mul, Nat.card_eq_fintype_card]
    ring

end NonSemisimple

section Central

variable {k : Type*} [CommSemiring k] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- *The size of a central conjugacy class*: the conjugacy class of a scalar matrix is a single
point. For $`\operatorname{GL}_2(\mathbb{F}_q)` these are the $`q - 1` central classes, the first of
the four families of conjugacy classes gathered in this file; nothing here is special to
{lean}`Fin 2` or to a field, so the statement is made for an arbitrary finite index type over a
commutative semiring.

The centralizer half of the statement, {name}`TauCeti.centralizer_scalar`, is in
{Lean.Doc.module}`TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic` with the rest
of the general-index material; only the class size is here, so that the foundational diagonal module
does not have to import conjugacy theory for it. -/
import scripts.DocRoles

set_option doc.verso true
@[simp]
theorem ncard_carrier_mk_scalar (u : kˣ) :
    (ConjClasses.mk (Matrix.GeneralLinearGroup.scalar ι u)).carrier.ncard = 1 :=
  ConjClasses.ncard_carrier_mk_of_mem_center (scalar_mem_center u)

end Central

end TauCeti
