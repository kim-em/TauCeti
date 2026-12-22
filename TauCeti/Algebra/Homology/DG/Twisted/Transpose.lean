/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Algebra.Hom.Opposite
public import TauCeti.Algebra.Homology.DG.Twisted.Complex
public import TauCeti.Algebra.Homology.DG.Twisted.Map
public import TauCeti.Algebra.Homology.DG.Module.Opposite
import scripts.DocRoles

set_option doc.verso true

/-!
# Transposes of twisting, continuation and parametrized cocycles

Let $`m` be a twisting cocycle on the generators $`P`, graded by $`\operatorname{ind}`, with values
in a differential graded algebra $`(A, d)`. Its *transpose* $`m^T`
({forward}`TauCeti.TwistingCocycle.transpose`) is the matrix

$`m^T(y, x) = -(-1)^{\binom{k}{2}} \cdot \operatorname{op}(m(x, y))`,
$`k = \operatorname{ind}(x) - \operatorname{ind}(y)`,

with values in the Koszul-signed graded opposite $`A^{\mathrm{op}}` of $`A`
({name}`TauCeti.GradedOpposite`), on the same generators graded by $`-\operatorname{ind}`. It is
again a twisting cocycle: the degree of $`\operatorname{op}(m(x, y))` is that of $`m(x, y)`, which
is the degree the reversed grading asks of the entry $`m^T y x`, and the matrix is one-sided for
$`-\operatorname{ind}` because $`m` is for $`\operatorname{ind}`. The twisting equation for
$`m^T y x` is that of $`m(x, y)` read in $`A^{\mathrm{op}}`, in which
$`\operatorname{op}(m(z, y)) \cdot \operatorname{op}(m(x, z))` is
$`\operatorname{op}(m(x, z) \cdot m(z, y))` up to the Koszul sign of the two degrees. The sign
$`-(-1)^{\binom{k}{2}}` is what makes the signs of the two twisting equations agree: since
$`\binom{a + b}{2} = \binom{a}{2} + \binom{b}{2} + a \cdot b`, it absorbs the Koszul sign and turns
the sign $`(-1)^{\operatorname{ind}(x) - \operatorname{ind}(z)}` of the twisting equation of $`m`
into the sign $`(-1)^{\operatorname{ind}(z) - \operatorname{ind}(y)}` of that of $`m^T`. Without it,
the summands through $`z` of the two sides would differ by $`(-1)^{1 + a \cdot b}` for
$`a = \operatorname{ind}(x) - \operatorname{ind}(z)` and
$`b = \operatorname{ind}(z) - \operatorname{ind}(y)`.

A differential graded left module $`M` over $`A` is a differential graded right module over
$`A^{\mathrm{op}}` ({name}`TauCeti.IsDGLeftModule.gradedOppositeRight`), so the twisted differential
of $`m^T` ({name}`TauCeti.twistedDifferential`) acts on $`P \to M`, with the generator $`y` in
degree $`\operatorname{ind}(y)`. On a homogeneous elementary tensor $`\alpha \otimes y`, with
$`\alpha` of degree $`q`, it is

$`\delta(\alpha \otimes y) = d(\alpha) \otimes y - \sum_x (-1)^{\binom{k}{2} + q \cdot k} \cdot (m(x, y) \cdot \alpha) \otimes x`,
$`k = \operatorname{ind}(x) - \operatorname{ind}(y)`

({forward}`TauCeti.TwistingCocycle.twistedDifferential_transpose_single_apply`): the entries of $`m`
act on the left, and the differential runs against the arrows of $`m`, from $`y` to every $`x` whose
coefficient $`m(x, y)` is nonzero, raising the index. This is the cochain complex of $`m` with
coefficients in a left module. In Morse theory, where $`m(x, y)` is the evaluation of the space of
trajectories from $`x` down to $`y`, it is the Morse coboundary with differential graded
coefficients, the cochain side of Poincaré duality; for coefficients in degree zero it is the
transpose of the Morse boundary, up to the signs above.

The matrix $`-m^T` also appears, with values in $`A` itself, as the twisting matrix
{name (scope := "TauCeti.Algebra.Homology.DG.Twisted.TwistedObject")}`TauCeti.TwistingCocycle.twistMatrix`
of a one-sided twisted object over the one-object differential graded category of $`A`, whose
composition is the Koszul-signed opposite product. The transpose here is instead a twisting cocycle
in its own right, so the twisted complexes and their API apply to it.

Transposition is natural in the algebra ({forward}`TauCeti.TwistingCocycle.transpose_map`): it
commutes with the image of a twisting cocycle under a morphism of differential graded algebras and
the induced morphism of graded opposites.

Continuation cocycles and their homotopies transpose as well, against their direction. For a
continuation cocycle $`\nu : mP \to mQ` ({name}`TauCeti.ContinuationCocycle`) the matrix

$`\nu^T(y, x) = (-1)^{\binom{k}{2}} \cdot \operatorname{op}(\nu(x, y))`,
$`k = \operatorname{ind}(x) - \operatorname{indQ}(y)`,

is a continuation cocycle $`mQ^T \to mP^T` ({forward}`TauCeti.ContinuationCocycle.transpose`), and
for a parametrized cocycle $`\eta` from $`\nu_0` to $`\nu_1` ({name}`TauCeti.ParametrizedCocycle`)
the matrix with the same sign is a parametrized cocycle from $`\nu_0^T` to $`\nu_1^T`
({forward}`TauCeti.ParametrizedCocycle.transpose`). The sign carries no extra $`-1`, unlike that of
$`m^T`: a twisting cocycle raises the twisted degree by one, a continuation cocycle preserves it,
and a parametrized cocycle lowers it by one, and with the same quadratic sign $`(-1)^{\binom{k}{2}}`
the three equations transpose to the equations of the same kind. Transposition fixes the Kronecker
cocycles and reverses composition, $`(\nu_1 \nu_2)^T = \nu_2^T \nu_1^T`
({forward}`TauCeti.ContinuationCocycle.transpose_refl`,
{forward}`TauCeti.ContinuationCocycle.transpose_comp`), commutes with reversing and composing
parametrized cocycles, and exchanges composing them on the right and on the left with continuation
cocycles.

With coefficients in a left module, the continuation map of $`\nu^T` sends $`\alpha \otimes y`, with
$`\alpha` of degree $`q`, to
$`\sum_x (-1)^{\binom{k}{2} + q \cdot k} \cdot (\nu(x, y) \cdot \alpha) \otimes x`
({forward}`TauCeti.ContinuationCocycle.continuationMap_transpose_single_apply`), and the homotopy
map of $`\eta^T` has the same form
({forward}`TauCeti.ParametrizedCocycle.homotopyMap_transpose_single_apply`). This is the cochain
side of the functoriality of twisted complexes: where the continuation map of a direct map
$`f : X \to Y` of Morse complexes is the pushforward $`f_*` on homology with differential graded
coefficients, the continuation map of its transpose is the pullback $`f^*` on the cochains with
coefficients in a left module. This cochain pullback is the one from which the Umkehr map
$`f_! = D_X \circ f^* \circ D_Y^{-1}` of Barraud–Damian–Humilière–Oancea is built through Poincaré
duality. Since $`\eta` transposes to a parametrized cocycle, homotopic continuation cocycles have
chain homotopic transposed continuation maps
({name}`TauCeti.ParametrizedCocycle.homotopyMap_twistedDifferential` applied to $`\eta^T`).

## Main definitions

* {forward}`TauCeti.TwistingCocycle.transpose`: the transpose $`m^T` over the graded opposite, on
  the reversed grading.
* {forward}`TauCeti.ContinuationCocycle.transpose`: the transpose $`\nu^T : mQ^T \to mP^T` of a
  continuation cocycle $`\nu : mP \to mQ`.
* {forward}`TauCeti.ParametrizedCocycle.transpose`: the transpose of a parametrized cocycle, between
  the transposed continuation cocycles.

## Main results

* {forward}`TauCeti.TwistingCocycle.transpose_m`: the entries of the transpose.
* {forward}`TauCeti.TwistingCocycle.unop_unop_transpose_transpose_m`: transposing twice returns the
  original entries.
* {forward}`TauCeti.TwistingCocycle.transpose_map`: transposition commutes with morphisms of
  differential graded algebras.
* {forward}`TauCeti.TwistingCocycle.twistedDifferential_transpose_single_apply`: the twisted
  differential of the transpose with coefficients in a left module, on homogeneous elementary
  tensors.
* {forward}`TauCeti.ContinuationCocycle.transpose_refl`,
  {forward}`TauCeti.ContinuationCocycle.transpose_comp`: transposition fixes the Kronecker cocycles
  and reverses composition.
* {forward}`TauCeti.ContinuationCocycle.unop_unop_transpose_transpose_ν`,
  {forward}`TauCeti.ParametrizedCocycle.unop_unop_transpose_transpose_h`: transposing a continuation
  or parametrized cocycle twice returns the original entries.
* {forward}`TauCeti.ContinuationCocycle.transpose_map_ν`,
  {forward}`TauCeti.ParametrizedCocycle.transpose_map_h`: transposition of continuation and
  parametrized cocycles commutes with morphisms of differential graded algebras.
* {forward}`TauCeti.ParametrizedCocycle.transpose_symm`,
  {forward}`TauCeti.ParametrizedCocycle.transpose_trans`: transposition commutes with reversing and
  composing parametrized cocycles.
* {forward}`TauCeti.ParametrizedCocycle.transpose_compRight_h`,
  {forward}`TauCeti.ParametrizedCocycle.transpose_compLeft_h`: transposition exchanges composing a
  parametrized cocycle on the right and on the left with a continuation cocycle.
* {forward}`TauCeti.ContinuationCocycle.continuationMap_transpose_single_apply`,
  {forward}`TauCeti.ParametrizedCocycle.homotopyMap_transpose_single_apply`: the continuation and
  homotopy maps of transposes with coefficients in a left module, on homogeneous elementary tensors.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 3.
* B. Keller, _Introduction to A-infinity algebras and modules_, Section 3.1, for the graded
  opposite.
-/

public section

namespace TauCeti

universe uR uA uB uP uQ uS uT uM

section TransposeEntry

open GradedOpposite InternalGrading

variable {R : Type uR} {A : Type uA} [CommRing R] [Ring A] [Algebra R A]
  {G : InternalGrading R A ℤ}

/-- *The transpose of a product.* For an entry {lean}`a` from {lean}`i` to {lean}`j` and an entry
{lean}`b` from {lean}`j` to {lean}`k`, of degrees $`j - i + c` and $`k - j + e`, the transpose sign
of $`i - k` times $`\operatorname{op} (a \cdot b)` is the product of the transposed factors in
reverse order, up to $`(-1)^{c e + c (j - k) + e (i - j)}`. Since
$`\binom{u + v}{2} = \binom{u}{2} + \binom{v}{2} + u v`, the transpose signs absorb the Koszul sign
of $`\operatorname{op} b \cdot \operatorname{op} a`, up to the degree offsets {lean}`c` and
{lean}`e`. -/
private theorem transposeSign_smul_op_mul [GradedAlgebra G.piece] {i j k c e : ℤ} {a b : A}
    (ha : a ∈ G.piece (j - i + c)) (hb : b ∈ G.piece (k - j + e)) :
    (quadraticExponent (i - k)).negOnePow • op G (a * b) =
      (c * e + c * (j - k) + e * (i - j)).negOnePow •
        ((quadraticExponent (j - k)).negOnePow • op G b *
          (quadraticExponent (i - j)).negOnePow • op G a) := by
  rw [smul_mul_smul_comm, op_mul G hb ha, smul_smul, smul_smul,
    show i - k = (i - j) + (j - k) by ring, quadraticExponent_add]
  congr 1
  simp only [← Int.negOnePow_add, Int.negOnePow_eq_iff]
  exact ⟨-(c * e), by ring⟩

end TransposeEntry

namespace TwistingCocycle

open GradedOpposite InternalGrading

variable {R : Type uR} {A : Type uA} [CommRing R] [Ring A] [Algebra R A]
  {G : InternalGrading R A ℤ} [GradedAlgebra G.piece] {d : A →ₗ[R] A}
  {P : Type uP} [Fintype P] {ind : P → ℤ}

/-- *The transpose of a twisting cocycle.* For a twisting cocycle {name}`m` on {lean}`P` graded by
{lean}`ind`, with values in {lean}`A`, the matrix
$`m^T(y, x) = -(-1)^{\binom{\operatorname{ind}(x) - \operatorname{ind}(y)}{2}} \cdot \operatorname{op}(m(x, y))`,
with values in the Koszul-signed graded opposite of {lean}`A` and its unchanged differential, is a
twisting cocycle on {lean}`P` graded by {lean}`-ind`. -/
noncomputable def transpose (m : TwistingCocycle G.piece d P ind) :
    TwistingCocycle (grading G).piece (GradedOpposite.differential G d) P (fun x ↦ -ind x) where
  m y x := -((quadraticExponent (ind x - ind y)).negOnePow • op G (m.m x y))
  mem_graded y x := neg_mem (by
    convert units_smul_op_mem_piece G _ (m.mem_graded x y) using 2
    ring)
  twisting y x := by
    -- Expand the left side by the twisting equation of `m x y`, read through `op`.
    rw [map_neg, LinearMapClass.map_smul_of_tower, differential_op, m.twisting x y, op_sum,
      Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    -- The summand through `z`, from `m x z * m z y`.
    rw [op_units_smul, smul_comm _ (ind x - ind z).negOnePow,
      transposeSign_smul_op_mul (c := 1) (e := 1) (m.mem_graded x z) (m.mem_graded z y),
      neg_mul_neg, smul_smul, ← Int.negOnePow_add, ← Units.neg_smul, ← Int.negOnePow_succ]
    congr 1
    rw [Int.negOnePow_eq_iff]
    exact ⟨1 + ind x - ind z, by ring⟩
  one_sided y x h := by
    rw [m.one_sided x y (by omega), op_zero, smul_zero, neg_zero]

/-- The entries of the transpose. -/
@[simp]
theorem transpose_m (m : TwistingCocycle G.piece d P ind) (y x : P) :
    m.transpose.m y x = -((quadraticExponent (ind x - ind y)).negOnePow • op G (m.m x y)) :=
  (rfl)

/-- Transposing twice returns the original entries, read through the two graded opposites: the
two transpose signs cancel. -/
theorem unop_unop_transpose_transpose_m (m : TwistingCocycle G.piece d P ind) (x y : P) :
    unop G (unop (grading G) (m.transpose.transpose.m x y)) = m.m x y := by
  simp [neg_add_eq_sub, smul_smul]

section Map

variable {B : Type uB} [Ring B] [Algebra R B] {G' : InternalGrading R B ℤ} [GradedAlgebra G'.piece]
  {d' : B →ₗ[R] B} {hA : IsDGAlgebra G.piece d} {hB : IsDGAlgebra G'.piece d'}

/-- *Transposition is natural* in the algebra: transposing the image of a twisting cocycle under a
morphism {lean}`f` of differential graded algebras gives the image of the transpose under the
induced morphism {lean}`f.gradedOpposite` of graded opposites. -/
theorem transpose_map (f : DGAlgHom hA hB) (m : TwistingCocycle G.piece d P ind) :
    (m.map f).transpose = m.transpose.map f.gradedOpposite := by
  refine TwistingCocycle.ext fun y x ↦ ?_
  rw [transpose_m, map_m, map_m, transpose_m, map_neg, map_zsmul_unit,
    DGAlgHom.gradedOpposite_apply, unop_op]

end Map

section LeftModule

variable {M : Type uM} [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
  {H : InternalGrading R M ℤ} [SetLike.GradedSMul G.piece H.piece]

/-- *The twisted differential of the transpose, with coefficients in a left module.* A graded left
{lean}`A`-module {lean}`M` is a right module over the graded opposite of {lean}`A`
({name}`TauCeti.GradedOpposite.leftToRightModule`). For the transpose of a twisting cocycle
{name}`m`, the twisted differential of a homogeneous elementary tensor $`\alpha \otimes y`, with
{lean}`α` of degree {lean}`q`, has {lean}`x`-component
$`(d(\alpha) \otimes y)_x - (-1)^{\binom{k}{2} + q \cdot k} \cdot (m(x, y) \cdot \alpha)` for
$`k = \operatorname{ind}(x) - \operatorname{ind}(y)`: the entry $`m(x, y)` of {name}`m` acts on
{lean}`α` on the left. -/
theorem twistedDifferential_transpose_single_apply [DecidableEq P]
    (m : TwistingCocycle G.piece d P ind) (dM : M →ₗ[R] M) (y x : P) {q : ℤ} {α : M}
    (hα : α ∈ H.piece q) :
    letI := leftToRightModule G H
    haveI := leftToRight_isScalarTower G H
    twistedDifferential m.transpose.m H.piece dM (Pi.single y α) x =
      (Pi.single y (dM α) : P → M) x -
        (quadraticExponent (ind x - ind y) + q * (ind x - ind y)).negOnePow • (m.m x y • α) := by
  let _ := leftToRightModule G H
  have _ := leftToRight_isScalarTower G H
  rw [twistedDifferential_single_apply (R := R) _ dM y x hα, sub_eq_add_neg, transpose_m,
    MulOpposite.op_neg, neg_smul, leftToRight_units_smul_smul_of_mem G H _ (m.mem_graded x y) hα,
    smul_neg, smul_smul, ← Int.negOnePow_add, ← Int.negOnePow_add]
  congr 3
  rw [Int.negOnePow_eq_iff]
  exact ⟨q - q * (ind x - ind y), by ring⟩

end LeftModule

end TwistingCocycle

/-! ### Transposing continuation and parametrized cocycles -/

namespace ContinuationCocycle

open GradedOpposite InternalGrading

variable {R : Type uR} {A : Type uA} [CommRing R] [Ring A] [Algebra R A]
  {G : InternalGrading R A ℤ} [GradedAlgebra G.piece] {d : A →ₗ[R] A}
  {P : Type uP} [Fintype P] {ind : P → ℤ} {Q : Type uQ} [Fintype Q] {indQ : Q → ℤ}
  {mP : TwistingCocycle G.piece d P ind} {mQ : TwistingCocycle G.piece d Q indQ}

/-- *The transpose of a continuation cocycle.* For a continuation cocycle {name}`ν` from {lean}`mP`
to {lean}`mQ`, the matrix
$`\nu^T(y, x) = (-1)^{\binom{\operatorname{ind}(x) - \operatorname{indQ}(y)}{2}} \cdot \operatorname{op}(\nu(x, y))`,
with values in the Koszul-signed graded opposite of {lean}`A`, is a continuation cocycle from
$`mQ^T` to $`mP^T`. -/
noncomputable def transpose (ν : ContinuationCocycle mP mQ) :
    ContinuationCocycle mQ.transpose mP.transpose where
  ν y x := (quadraticExponent (ind x - indQ y)).negOnePow • op G (ν.ν x y)
  mem_graded y x := by
    convert units_smul_op_mem_piece G _ (ν.mem_graded x y) using 2
    ring
  continuation y x := by
    rw [LinearMapClass.map_smul_of_tower, differential_op, ν.continuation x y, op_add, op_sum,
      op_sum, smul_add, Finset.smul_sum, Finset.smul_sum, add_comm]
    congr 1 <;> refine Finset.sum_congr rfl fun z _ ↦ ?_
    · -- The summand through `z : Q`, from `ν x z * mQ z y`.
      rw [op_units_smul, smul_comm _ (ind x - indQ z - 1).negOnePow,
        transposeSign_smul_op_mul (c := 0) (e := 1) (by rw [add_zero]; exact ν.mem_graded x z)
          (mQ.mem_graded z y), TwistingCocycle.transpose_m, smul_smul, ← Int.negOnePow_add,
        Int.negOnePow_odd _ (by rw [Int.odd_iff]; omega), Units.neg_smul, one_smul, neg_mul]
    · -- The summand through `z : P`, from `mP x z * ν z y`.
      rw [transposeSign_smul_op_mul (c := 1) (e := 0) (mP.mem_graded x z)
          (by rw [add_zero]; exact ν.mem_graded z y), TwistingCocycle.transpose_m, mul_neg,
        smul_neg, ← Units.neg_smul, ← Int.negOnePow_succ]
      congr 2
      ring

/-- The entries of the transpose of a continuation cocycle. -/
@[simp]
theorem transpose_ν (ν : ContinuationCocycle mP mQ) (y : Q) (x : P) :
    ν.transpose.ν y x = (quadraticExponent (ind x - indQ y)).negOnePow • op G (ν.ν x y) :=
  (rfl)

/-- Transposing twice returns the original entries, read through the two graded opposites: the
two transpose signs cancel. -/
theorem unop_unop_transpose_transpose_ν (ν : ContinuationCocycle mP mQ) (x : P) (y : Q) :
    unop G (unop (grading G) (ν.transpose.transpose.ν x y)) = ν.ν x y := by
  simp [neg_add_eq_sub, smul_smul]

/-- The transpose of the zero continuation cocycle is zero. -/
@[simp]
theorem transpose_zero : (0 : ContinuationCocycle mP mQ).transpose = 0 := by
  refine ext fun y x ↦ ?_
  simp [op_zero]

/-- The transpose of the Kronecker continuation cocycle of {lean}`m` is the Kronecker continuation
cocycle of the transpose of {lean}`m`. -/
@[simp]
theorem transpose_refl [DecidableEq P] (hd : d 1 = 0) (m : TwistingCocycle G.piece d P ind) :
    (refl hd m).transpose =
      refl (by rw [← op_one G, differential_op, hd, op_zero]) m.transpose := by
  refine ext fun y x ↦ ?_
  rw [transpose_ν, refl_ν, refl_ν, Matrix.one_apply, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy
    simp [op_one]
  · simp [hxy, Ne.symm hxy, op_zero]

/-- *Transposition reverses composition*: the transpose of the composite of
{lean}`(ν₁ : ContinuationCocycle mP mQ)` and {lean}`(ν₂ : ContinuationCocycle mQ mS)` is the
composite of $`\nu_2^T : mS^T \to mQ^T` and $`\nu_1^T : mQ^T \to mP^T`. -/
@[simp]
theorem transpose_comp {S : Type uS} [Fintype S] {indS : S → ℤ}
    {mS : TwistingCocycle G.piece d S indS} (h : IsDGAlgebra G.piece d)
    (ν₁ : ContinuationCocycle mP mQ) (ν₂ : ContinuationCocycle mQ mS) :
    (ν₁.comp h ν₂).transpose = ν₂.transpose.comp h.gradedOpposite ν₁.transpose := by
  refine ext fun y x ↦ ?_
  rw [transpose_ν, comp_ν, comp_ν, Matrix.mul_apply, Matrix.mul_apply, op_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Matrix.of_apply, Matrix.of_apply, Matrix.of_apply, Matrix.of_apply, transpose_ν, transpose_ν,
    transposeSign_smul_op_mul (c := 0) (e := 0) (by rw [add_zero]; exact ν₁.mem_graded x z)
      (by rw [add_zero]; exact ν₂.mem_graded z y)]
  simp only [zero_mul, add_zero, Int.negOnePow_zero, one_smul]

section Map

variable {B : Type uB} [Ring B] [Algebra R B] {G' : InternalGrading R B ℤ} [GradedAlgebra G'.piece]
  {d' : B →ₗ[R] B} {hA : IsDGAlgebra G.piece d} {hB : IsDGAlgebra G'.piece d'}

/-- *Transposition of continuation cocycles is natural* in the algebra: the entries of the transpose
of the image of {name}`ν` under a morphism {lean}`f` of differential graded algebras are the images
of the entries of the transpose of {name}`ν` under the induced morphism {lean}`f.gradedOpposite`. -/
theorem transpose_map_ν (f : DGAlgHom hA hB) (ν : ContinuationCocycle mP mQ) (y : Q) (x : P) :
    (ν.map f).transpose.ν y x = f.gradedOpposite (ν.transpose.ν y x) := by
  rw [transpose_ν, map_ν, transpose_ν, map_zsmul_unit, DGAlgHom.gradedOpposite_apply, unop_op]

end Map

section LeftModule

variable {M : Type uM} [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
  {H : InternalGrading R M ℤ} [SetLike.GradedSMul G.piece H.piece]

/-- *The continuation map of the transpose, with coefficients in a left module.* A graded left
{lean}`A`-module {lean}`M` is a right module over the graded opposite of {lean}`A`
({name}`TauCeti.GradedOpposite.leftToRightModule`). The transpose of a continuation cocycle
$`\nu : mP \to mQ` sends a homogeneous elementary tensor $`\alpha \otimes y`, with {lean}`α` of
degree {lean}`q`, to the sum over {lean}`x` of
$`(-1)^{\binom{k}{2} + q \cdot k} \cdot (\nu(x, y) \cdot \alpha) \otimes x` for
$`k = \operatorname{ind}(x) - \operatorname{indQ}(y)`: the entry $`\nu x y` acts on {lean}`α` on the
left, against the direction of {name}`ν`. -/
theorem continuationMap_transpose_single_apply [DecidableEq Q] (ν : ContinuationCocycle mP mQ)
    (y : Q) {q : ℤ} {α : M} (hα : α ∈ H.piece q) (x : P) :
    letI := leftToRightModule G H
    haveI := leftToRight_isScalarTower G H
    continuationMap R M ν.transpose.ν (Pi.single y α) x =
      (quadraticExponent (ind x - indQ y) + q * (ind x - indQ y)).negOnePow • (ν.ν x y • α) := by
  let _ := leftToRightModule G H
  have _ := leftToRight_isScalarTower G H
  rw [continuationMap_single_apply, transpose_ν,
    leftToRight_units_smul_smul_of_mem G H _ (ν.mem_graded x y) hα, ← Int.negOnePow_sub]
  congr 2
  ring

end LeftModule

end ContinuationCocycle

namespace ParametrizedCocycle

open GradedOpposite InternalGrading

variable {R : Type uR} {A : Type uA} [CommRing R] [Ring A] [Algebra R A]
  {G : InternalGrading R A ℤ} [GradedAlgebra G.piece] {d : A →ₗ[R] A}
  {P : Type uP} [Fintype P] {ind : P → ℤ} {Q : Type uQ} [Fintype Q] {indQ : Q → ℤ}
  {mP : TwistingCocycle G.piece d P ind} {mQ : TwistingCocycle G.piece d Q indQ}
  {ν₀ ν₁ ν₂ : ContinuationCocycle mP mQ}

/-- *The transpose of a parametrized cocycle.* For a parametrized cocycle {lean}`η` from {lean}`ν₀`
to {lean}`ν₁`, the matrix
$`\eta^T(y, x) = (-1)^{\binom{\operatorname{ind}(x) - \operatorname{indQ}(y)}{2}} \cdot \operatorname{op}(\eta(x, y))`
is a parametrized cocycle from $`\nu_0^T` to $`\nu_1^T`. -/
noncomputable def transpose (η : ParametrizedCocycle ν₀ ν₁) :
    ParametrizedCocycle ν₀.transpose ν₁.transpose where
  h y x := (quadraticExponent (ind x - indQ y)).negOnePow • op G (η.h x y)
  mem_graded y x := by
    convert units_smul_op_mem_piece G _ (η.mem_graded x y) using 2
    ring
  parametrized y x := by
    rw [LinearMapClass.map_smul_of_tower, differential_op, η.parametrized x y, op_add, op_add,
      op_sub, op_sum, op_sum, smul_add, smul_add, smul_sub, Finset.smul_sum, Finset.smul_sum,
      add_right_comm]
    -- The difference of the transposed continuation cocycles matches on the nose; compare the sums.
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) ?_ <;>
      refine Finset.sum_congr rfl fun z _ ↦ ?_
    · -- The summand through `z : Q`, from `η x z * mQ z y`.
      rw [TwistingCocycle.transpose_m, neg_mul, smul_neg, ← Units.neg_smul, ← Int.negOnePow_succ,
        op_units_smul, smul_comm _ (ind x - indQ z).negOnePow,
        transposeSign_smul_op_mul (c := -1) (e := 1)
          (by rw [← sub_eq_add_neg]; exact η.mem_graded x z) (mQ.mem_graded z y),
        smul_smul, ← Int.negOnePow_add]
      congr 1
      rw [Int.negOnePow_eq_iff, Int.even_iff]
      omega
    · -- The summand through `z : P`, from `mP x z * η z y`.
      rw [TwistingCocycle.transpose_m, mul_neg, smul_neg, ← Units.neg_smul, ← Int.negOnePow_succ,
        op_units_smul, smul_comm _ (ind x - ind z).negOnePow,
        transposeSign_smul_op_mul (c := 1) (e := -1) (mP.mem_graded x z)
          (by rw [← sub_eq_add_neg]; exact η.mem_graded z y),
        smul_smul, ← Int.negOnePow_add]
      congr 1
      rw [Int.negOnePow_eq_iff, Int.even_iff]
      omega

/-- The entries of the transpose of a parametrized cocycle. -/
@[simp]
theorem transpose_h (η : ParametrizedCocycle ν₀ ν₁) (y : Q) (x : P) :
    η.transpose.h y x = (quadraticExponent (ind x - indQ y)).negOnePow • op G (η.h x y) :=
  (rfl)

/-- Transposing a parametrized cocycle twice returns the original entries, read through the two
graded opposites: the two transpose signs cancel. -/
theorem unop_unop_transpose_transpose_h (η : ParametrizedCocycle ν₀ ν₁) (x : P) (y : Q) :
    unop G (unop (grading G) (η.transpose.transpose.h x y)) = η.h x y := by
  simp [neg_add_eq_sub, smul_smul]

/-- The transpose of the zero parametrized cocycle between equal continuation cocycles is zero. -/
@[simp]
theorem transpose_ofEq (hν : ν₀ = ν₁) : (ofEq hν).transpose = ofEq (congrArg _ hν) := by
  refine ext fun y x ↦ ?_
  simp [op_zero]

/-- Transposition commutes with reversing a parametrized cocycle. -/
@[simp]
theorem transpose_symm (η : ParametrizedCocycle ν₀ ν₁) : η.symm.transpose = η.transpose.symm := by
  refine ext fun y x ↦ ?_
  simp [op_neg]

/-- Transposition commutes with composing parametrized cocycles. -/
@[simp]
theorem transpose_trans (η₁ : ParametrizedCocycle ν₀ ν₁) (η₂ : ParametrizedCocycle ν₁ ν₂) :
    (η₁.trans η₂).transpose = η₁.transpose.trans η₂.transpose := by
  refine ext fun y x ↦ ?_
  simp [op_add]

section Whisker

variable {S : Type uS} [Fintype S] {indS : S → ℤ} {mS : TwistingCocycle G.piece d S indS}
  {T : Type uT} [Fintype T] {indT : T → ℤ} {mT : TwistingCocycle G.piece d T indT}
  (hA : IsDGAlgebra G.piece d)

/-- *Transposition turns composing on the right into composing on the left*: for
{lean}`(μ : ContinuationCocycle mQ mS)`, the transpose of $`\eta \mu` has the entries of
$`\tau(\mu^T) \eta^T`. The two are parametrized cocycles between $`(\nu_0 \mu)^T` and
$`(\nu_1 \mu)^T` and between $`\mu^T \nu_0^T` and $`\mu^T \nu_1^T`, which agree by
{name}`TauCeti.ContinuationCocycle.transpose_comp`. -/
theorem transpose_compRight_h (η : ParametrizedCocycle ν₀ ν₁) (μ : ContinuationCocycle mQ mS)
    (y : S) (x : P) :
    (η.compRight hA μ).transpose.h y x =
      (η.transpose.compLeft hA.gradedOpposite μ.transpose).h y x := by
  rw [transpose_h, compRight_h, compLeft_h, Matrix.mul_apply, Matrix.mul_apply, op_sum,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp only [Matrix.of_apply, Matrix.signTwist_apply, transpose_h, ContinuationCocycle.transpose_ν]
  rw [transposeSign_smul_op_mul (c := -1) (e := 0)
      (by rw [← sub_eq_add_neg]; exact η.mem_graded x w) (by rw [add_zero]; exact μ.mem_graded w y)]
  simp only [smul_mul_assoc]
  congr 2
  ring

/-- *Transposition turns composing on the left into composing on the right*: for
{lean}`(μ : ContinuationCocycle mT mP)`, the transpose of $`\tau(\mu) \eta` has the entries of
$`\eta^T \mu^T`. The two are parametrized cocycles between $`(\mu \nu_0)^T` and $`(\mu \nu_1)^T` and
between $`\nu_0^T \mu^T` and $`\nu_1^T \mu^T`, which agree by
{name}`TauCeti.ContinuationCocycle.transpose_comp`. -/
theorem transpose_compLeft_h (η : ParametrizedCocycle ν₀ ν₁) (μ : ContinuationCocycle mT mP)
    (y : Q) (x : T) :
    (η.compLeft hA μ).transpose.h y x =
      (η.transpose.compRight hA.gradedOpposite μ.transpose).h y x := by
  rw [transpose_h, compLeft_h, compRight_h, Matrix.mul_apply, Matrix.mul_apply, op_sum,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp only [Matrix.of_apply, Matrix.signTwist_apply, transpose_h, ContinuationCocycle.transpose_ν]
  -- The sign twist of `μ` cancels the Koszul sign of the transposed product.
  rw [smul_mul_assoc, op_units_smul, smul_comm _ (ind w - indT x).negOnePow,
    transposeSign_smul_op_mul (c := 0) (e := -1) (by rw [add_zero]; exact μ.mem_graded x w)
      (by rw [← sub_eq_add_neg]; exact η.mem_graded w y),
    smul_smul, ← Int.negOnePow_add, Int.negOnePow_even _ ⟨ind w - indT x, by ring⟩, one_smul]

end Whisker

section Map

variable {B : Type uB} [Ring B] [Algebra R B] {G' : InternalGrading R B ℤ} [GradedAlgebra G'.piece]
  {d' : B →ₗ[R] B} {hA : IsDGAlgebra G.piece d} {hB : IsDGAlgebra G'.piece d'}

/-- *Transposition of parametrized cocycles is natural* in the algebra: the entries of the transpose
of the image of {lean}`η` under a morphism {lean}`f` of differential graded algebras are the images
of the entries of the transpose of {lean}`η` under the induced morphism {lean}`f.gradedOpposite`. -/
theorem transpose_map_h (f : DGAlgHom hA hB) (η : ParametrizedCocycle ν₀ ν₁) (y : Q) (x : P) :
    (η.map f).transpose.h y x = f.gradedOpposite (η.transpose.h y x) := by
  rw [transpose_h, map_h, transpose_h, map_zsmul_unit, DGAlgHom.gradedOpposite_apply, unop_op]

end Map

section LeftModule

variable {M : Type uM} [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
  {H : InternalGrading R M ℤ} [SetLike.GradedSMul G.piece H.piece]

/-- *The homotopy map of the transpose, with coefficients in a left module.* For a parametrized
cocycle {lean}`η` and a homogeneous elementary tensor $`\alpha \otimes y`, with {lean}`α` of degree
{lean}`q`, the homotopy map of $`\eta^T` has {lean}`x`-component
$`(-1)^{\binom{k}{2} + q \cdot k} \cdot (\eta(x, y) \cdot \alpha)` for
$`k = \operatorname{ind}(x) - \operatorname{indQ}(y)`. The sign is that of the continuation map of a
transpose ({name}`TauCeti.ContinuationCocycle.continuationMap_transpose_single_apply`): the Koszul
sign $`(-1)^q` of the homotopy map and the sign $`(-1)^{q \cdot (-k - 1)}` of the left action of
$`\eta x y`, of degree $`-k - 1`, multiply to $`(-1)^{q \cdot k}`. -/
theorem homotopyMap_transpose_single_apply [DecidableEq Q] (η : ParametrizedCocycle ν₀ ν₁)
    (y : Q) {q : ℤ} {α : M} (hα : α ∈ H.piece q) (x : P) :
    letI := leftToRightModule G H
    haveI := leftToRight_isScalarTower G H
    homotopyMap η.transpose.h H.piece (Pi.single y α) x =
      (quadraticExponent (ind x - indQ y) + q * (ind x - indQ y)).negOnePow • (η.h x y • α) := by
  let _ := leftToRightModule G H
  have _ := leftToRight_isScalarTower G H
  rw [homotopyMap_single_apply _ y hα, transpose_h,
    leftToRight_units_smul_smul_of_mem G H _ (η.mem_graded x y) hα, smul_smul, ← Int.negOnePow_sub,
    ← Int.negOnePow_sub, ← Int.negOnePow_neg]
  congr 2
  ring

end LeftModule

end ParametrizedCocycle

end TauCeti
