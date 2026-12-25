/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.NonzeroVectors.Pi
import Batteries.Data.Fin.Fold
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Lift
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.PrescribedRowColumn
import TauCeti.SetTheory.Cardinal.Finite
import scripts.DocRoles

set_option doc.verso true

/-!
# Direct and mirror data modulo $`N`, and the operator $`\operatorname{Up}`

Let $`A` be a commutative ring with a reduction $`\operatorname{red}` (a ring homomorphism from $`A`
to $`R`) onto a finite ring $`R`, and $`F` an $`A`-algebra. In the application, $`P` is a set of
places above a prime $`N` that splits completely in a CM field $`E`, one in each conjugate pair,
$`F = \prod_{w \in P} E_w`, $`A` is its ring of integers and $`R = (\mathbb{Z}/N)^P`. A _lift_ from
a representation $`\pi` of $`\operatorname{GL}_m(F)` on $`V` to a representation $`\pi'` of
$`\operatorname{GL}_{m'}(F)` on $`V'` is a $`k`-linear map $`L` from functions
$`\operatorname{Matrix}(m', m, R) \to k` to $`k`-linear maps $`V \to V'`; its argument is a
_datum_ $`\Psi`, a function of the reduction of an integral $`m' \times m` matrix. The index types
carry distinguished indices $`l : m` and $`l' : m'`, the last indices. The data used are

* {forward}`TauCeti.ThetaLift.lastColDatum` (with $`k`, $`l`, $`z`) and
  {forward}`TauCeti.ThetaLift.lastRowDatum` (with $`k`, $`l'`, $`y`), the indicators of the matrices
  whose column $`l` is $`z`, respectively whose row $`l'` is $`y`;
* the _direct datum_ {forward}`TauCeti.ThetaLift.directDatum` (with $`k`, $`l`, $`l'`), the
  indicator of the matrices whose column $`l` is the standard basis vector at $`l'`;
* for a function $`\psi : R \to k`, the _mirror datum_
  $`\operatorname{mirrorDatum}(\psi, l, l') : T \mapsto \psi(T_{l' l})` and
  $`\operatorname{charDatum}(\psi, l', y) : T \mapsto \psi(T_{l'} \cdot y)`. In the application
  $`\psi` is the character $`c \mapsto \psi_{\mathbb{A}}(-c / N)` of $`(\mathbb{Z}/N)^P` obtained
  from the standard additive character $`\psi_{\mathbb{A}}` of the finite adeles; nothing below uses
  more than that $`\psi` is a function.

For an element $`D` of $`\operatorname{GL}_m(F)`, in the application
$`\operatorname{diag}(1, \ldots, 1, N^{-1})` at the places of $`P`, and an
_$`\operatorname{Up}`-family_ $`g` ({forward}`TauCeti.ThetaLift.IsUpFamily`: integral matrices
$`g(y)` whose reductions have column $`l` and row $`l` equal to $`y`), the operator
$`\operatorname{Up}` is
$`\operatorname{upOperator}(\pi, D, l, g, \psi) = \pi(D) \sum_y \psi(y_l) \pi(g(y))`, the sum over
the vectors $`y` of $`m \to R` whose entry at $`l` is a unit.

A lift _obeys the lift law with factor $`\gamma`_ ({forward}`TauCeti.ThetaLift.LiftLaw`) if it is
equivariant for the integral points acting on data through their reductions,
$`\pi'(b) L(\Psi^{a,b})(\pi(a) \varphi) = L(\Psi) \varphi` with $`\Psi^{a,b}(T) = \Psi(b T a)`, and
$`\pi'(D') L(\Psi_{\mathrm{row}}) \varphi = \gamma \cdot L(\mathrm{direct})(\pi(D) \varphi)` for the
indicator $`\Psi_{\mathrm{row}}` of the matrices whose row $`l'` is the standard basis vector at
$`l`. For $`R = P \to \mathbb{F}`, a vector $`\varphi` is _ramified_
({forward}`TauCeti.ThetaLift.IsRamified`) if, at every place $`w \in P`, it is $`\psi - \pi(x) \psi`
for an integral unit scalar $`x` that is $`1` modulo $`N` at the other places.

The proofs expand the data over residues and apply the lift law term by term. On a ramified vector,
a lift kills every datum invariant under the scalings at one place
({forward}`TauCeti.ThetaLift.LiftLaw.apply_eq_zero_of_isRamified`). This removes the residues whose
corner entry is not a unit, or whose column vanishes at some place; the lift law identifies each
remaining term with a direct lift or a lift by $`\Psi_{\mathrm{row}}`, moved by an integral matrix.

## Main definitions

* {forward}`TauCeti.ThetaLift.lastColDatum`, {forward}`TauCeti.ThetaLift.lastRowDatum`,
  {forward}`TauCeti.ThetaLift.directDatum`, {forward}`TauCeti.ThetaLift.mirrorDatum`,
  {forward}`TauCeti.ThetaLift.charDatum`: the data.
* {forward}`TauCeti.ThetaLift.IsUpFamily` and {forward}`TauCeti.ThetaLift.upOperator`: the operator
  $`\operatorname{Up}`.
* {forward}`TauCeti.ThetaLift.LiftLaw`: the lift law with factor $`\gamma`.
* {forward}`TauCeti.ThetaLift.IsRamified`: ramified vectors.
* {forward}`TauCeti.ThetaLift.gluedLift`: the glued double lift
  $`\pi''(D'') \sum_y L'(\mathrm{char}_y) \circ L(\mathrm{lastCol}_y)`.
* {forward}`TauCeti.ThetaLift.directChain`, {forward}`TauCeti.ThetaLift.gluedChain`: the composites
  of the first lifts of a chain with direct data, and of its first glued double lifts.

## Main results

* {forward}`TauCeti.ThetaLift.exists_isUpFamily`: $`\operatorname{Up}`-families exist when the
  reduction is surjective and reflects units.
* {forward}`TauCeti.ThetaLift.LiftLaw.mirrorDatum_eq_upOperator_directDatum`,
  {forward}`TauCeti.ThetaLift.LiftLaw.mirrorDatum_eq_smul_directDatum_upOperator` and
  {forward}`TauCeti.ThetaLift.LiftLaw.upOperator_directDatum`: on ramified vectors,
  $`\pi'(D') L(\mathrm{mirror}) \varphi = \operatorname{Up}(L(\mathrm{direct}) \varphi) = \gamma \cdot L(\mathrm{direct})(\operatorname{Up} \varphi)`.
* {forward}`TauCeti.ThetaLift.LiftLaw.isRamified_apply`,
  {forward}`TauCeti.ThetaLift.IsRamified.upOperator` and
  {forward}`TauCeti.ThetaLift.IsRamified.upOperator_pow`: lifts, $`\operatorname{Up}` and its powers
  keep vectors ramified.
* {forward}`TauCeti.ThetaLift.LiftLaw.gluedLift_apply_eq_smul`: on ramified vectors, a glued double
  lift is $`\#\mathrm{prim} \cdot \gamma' \gamma` times the two direct lifts after
  $`\operatorname{Up}`, where $`\#\mathrm{prim}` counts the vectors nonzero at every place
  ({name}`TauCeti.piNonzeroVectors`).
* {forward}`TauCeti.ThetaLift.gluedChain_eq_smul_directChain`: on ramified vectors, the first $`p`
  glued double lifts of a chain are
  $`\prod_{i<p} (d_i \cdot \#\mathrm{prim}_i \cdot \prod_{j<2i+2} \gamma_j)` times the first $`2p`
  direct lifts after $`\operatorname{Up}^p`.
* {forward}`TauCeti.ThetaLift.GluingClasses`: the tuples of middle residue vectors.
* {forward}`TauCeti.ThetaLift.gluedChainSummand`: the chain for a fixed tuple of middle residue
  vectors.
* {forward}`TauCeti.ThetaLift.gluedChain_eq_smul_sum_gluedChainSummand`: expansion of a glued chain
  over tuples of middle residue vectors, with its common scalar factored out. The cardinality lemmas
  {forward}`TauCeti.ThetaLift.card_gluingClasses_eq_pow_sum`,
  {forward}`TauCeti.ThetaLift.card_gluingClasses_le`, and
  {forward}`TauCeti.ThetaLift.card_gluingClasses_fun_le` control the multiplicity by the middle
  ranks.

## References

* The formal proof whose route this follows: the folder
  [grh](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh) of
  https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207 (Apache
  2.0), file [src/New/UpperBound/Objects/LiftLawsModuloN.lean][LiftLawsModuloN]; the expansion of
  glued chains over residue vectors follows
  [src/New/UpperBound/Divisibility/ChainDatumExpansion.lean][ChainDatumExpansion] at the same commit
  (Copyright 2026 Anthropic, PBC).
* The expansion of glued chains over residue vectors: Adapted from Tau Ceti PR #49220 by
  sqrt-of-2.

[LiftLawsModuloN]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Objects/LiftLawsModuloN.lean
[ChainDatumExpansion]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Divisibility/ChainDatumExpansion.lean
-/

public section

open Matrix Matrix.GeneralLinearGroup Finset

namespace TauCeti.ThetaLift

/-! ### Data on matrices over a residue ring -/

section Data

variable (k : Type*) {R m m' : Type*}

/-- The datum {lean}`lastColDatum k l z` on $`m' \times m` matrices: the indicator of the matrices
whose column {lean}`l` is {lean}`z`. -/
def lastColDatum [Zero k] [One k] [DecidableEq R] [Fintype m'] (l : m) (z : m' → R)
    (T : Matrix m' m R) : k :=
  if T.col l = z then 1 else 0

/-- The datum {lean}`lastRowDatum k l' y` on $`m' \times m` matrices: the indicator of the matrices
whose row {lean}`l'` is {lean}`y`. -/
def lastRowDatum [Zero k] [One k] [DecidableEq R] [Fintype m] (l' : m') (y : m → R)
    (T : Matrix m' m R) : k :=
  if T.row l' = y then 1 else 0

/-- The direct datum: the indicator of the matrices whose column {lean}`l` is the standard basis
vector at {lean}`l'`. -/
def directDatum [Zero k] [One k] [Zero R] [One R] [DecidableEq R] [Fintype m'] [DecidableEq m']
    (l : m) (l' : m') : Matrix m' m R → k :=
  lastColDatum k l (Pi.single l' 1)

variable {k}

/-- The mirror datum of $`\psi : R \to k`: the value of {lean}`ψ` at the entry $`(l', l)` of a
matrix. -/
def mirrorDatum (ψ : R → k) (l : m) (l' : m') (T : Matrix m' m R) : k :=
  ψ (T l' l)

/-- The datum {lean}`charDatum ψ l' y`: the value of {lean}`ψ` at the pairing of the row {lean}`l'`
of a matrix with {lean}`y`. -/
def charDatum [Fintype m] [Mul R] [AddCommMonoid R] (ψ : R → k) (l' : m') (y : m → R)
    (T : Matrix m' m R) : k :=
  ψ (T.row l' ⬝ᵥ y)

variable (k)

@[simp]
theorem lastColDatum_apply [Zero k] [One k] [DecidableEq R] [Fintype m'] (l : m) (z : m' → R)
    (T : Matrix m' m R) : lastColDatum k l z T = if T.col l = z then 1 else 0 :=
  (rfl)

@[simp]
theorem lastRowDatum_apply [Zero k] [One k] [DecidableEq R] [Fintype m] (l' : m') (y : m → R)
    (T : Matrix m' m R) : lastRowDatum k l' y T = if T.row l' = y then 1 else 0 :=
  (rfl)

theorem directDatum_def [Zero k] [One k] [Zero R] [One R] [DecidableEq R] [Fintype m']
    [DecidableEq m'] (l : m) (l' : m') :
    directDatum k l l' = lastColDatum k (R := R) l (Pi.single l' 1) :=
  (rfl)

variable {k}

@[simp]
theorem mirrorDatum_apply (ψ : R → k) (l : m) (l' : m') (T : Matrix m' m R) :
    mirrorDatum ψ l l' T = ψ (T l' l) :=
  (rfl)

@[simp]
theorem charDatum_apply [Fintype m] [Mul R] [AddCommMonoid R] (ψ : R → k) (l' : m') (y : m → R)
    (T : Matrix m' m R) : charDatum ψ l' y T = ψ (T.row l' ⬝ᵥ y) :=
  (rfl)

/-- The mirror datum is {name}`charDatum` at the standard basis vector. -/
@[simp]
theorem charDatum_single_one [Fintype m] [DecidableEq m] [NonAssocSemiring R] (ψ : R → k)
    (l : m) (l' : m') : charDatum ψ l' (Pi.single l 1) = mirrorDatum ψ l l' := by
  ext T
  simp

variable (k) in
/-- Multiplying on the left by an invertible matrix {lean}`M` moves the prescribed column {lean}`z`
to {lean}`M *ᵥ z`. -/
theorem lastColDatum_mul_left [Zero k] [One k] [Semiring R] [DecidableEq R] [Fintype m']
    [DecidableEq m'] (l : m) {M : Matrix m' m' R} (hM : IsUnit M) (z : m' → R)
    (T : Matrix m' m R) : lastColDatum k l (M *ᵥ z) (M * T) = lastColDatum k l z T := by
  simp [col_mul_eq_mulVec_col, (mulVec_injective_of_isUnit hM).eq_iff]

variable (k) in
/-- Multiplying on the right by an invertible matrix {lean}`M` moves the prescribed row {lean}`y` to
{lean}`y ᵥ* M`. -/
theorem lastRowDatum_mul_right [Zero k] [One k] [Semiring R] [DecidableEq R] [Fintype m]
    [DecidableEq m] (l' : m') {M : Matrix m m R} (hM : IsUnit M) (y : m → R)
    (T : Matrix m' m R) : lastRowDatum k l' (y ᵥ* M) (T * M) = lastRowDatum k l' y T := by
  simp [row_mul_eq_vecMul_row, (vecMul_injective_of_isUnit hM).eq_iff]

/-- The mirror datum of a product {lean}`T * M` is {name}`charDatum` at the column {lean}`l` of
{lean}`M`.
-/
theorem mirrorDatum_mul_right [Fintype m] [Mul R] [AddCommMonoid R] (ψ : R → k) (l : m) (l' : m')
    (M : Matrix m m R) (T : Matrix m' m R) :
    mirrorDatum ψ l l' (T * M) = charDatum ψ l' (M.col l) T := by
  rw [mirrorDatum_apply, charDatum_apply, mul_apply', row_apply', col_apply']

variable [Semiring k] [Monoid R] [Fintype R] [DecidableEq R]

/-- The sum over the vectors $`z` with a unit entry at {lean}`l'` of $`\psi(z_{l'})` times the
indicator of column {lean}`l` equal to $`z` is {lean}`ψ` of the entry $`(l', l)` where that entry is
a unit, and $`0` elsewhere. -/
theorem sum_smul_lastColDatum [Fintype m'] [DecidableEq m'] (ψ : R → k) (l : m) (l' : m') :
    ∑ z ∈ univ.filter (fun z : m' → R ↦ IsUnit (z l')), ψ (z l') • lastColDatum k l z =
      fun T ↦ if IsUnit (T l' l) then ψ (T l' l) else 0 := by
  ext T
  simp only [Finset.sum_apply, Pi.smul_apply, lastColDatum_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  rw [Finset.sum_ite_eq]
  simp

/-- The row analogue of {name}`TauCeti.ThetaLift.sum_smul_lastColDatum`. -/
theorem sum_smul_lastRowDatum [Fintype m] [DecidableEq m] (ψ : R → k) (l : m) (l' : m') :
    ∑ y ∈ univ.filter (fun y : m → R ↦ IsUnit (y l)), ψ (y l) • lastRowDatum k l' y =
      fun T : Matrix m' m R ↦ if IsUnit (T l' l) then ψ (T l' l) else 0 := by
  ext T
  simp only [Finset.sum_apply, Pi.smul_apply, lastRowDatum_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  rw [Finset.sum_ite_eq]
  simp

end Data

/-! ### The operator $`\operatorname{Up}` -/

section UpFamily

variable {k A F R : Type*} [CommRing k] [CommRing A] [CommRing F] [Algebra A F] [CommRing R]
  {m : Type*} [Fintype m] [DecidableEq m] {V : Type*} [AddCommGroup V] [Module k V]

/-- A family {lean}`g` of integral matrices is an _$`\operatorname{Up}`-family_ at the index
{lean}`l` if, for every vector $`y` of $`m \to R` with a unit entry at {lean}`l`, the reduction of
$`g(y)` has $`y` as its column {lean}`l` and as its row {lean}`l`. -/
structure IsUpFamily (red : A →+* R) (l : m) (g : (m → R) → GL m A) : Prop where
  col_eq (y : m → R) (hy : IsUnit (y l)) : (map red (g y) : Matrix m m R).col l = y
  row_eq (y : m → R) (hy : IsUnit (y l)) : (map red (g y) : Matrix m m R).row l = y

/-- $`\operatorname{Up}`-families exist when the reduction is surjective and reflects units, as the
reduction of a product of complete local rings onto their residue fields does. -/
theorem exists_isUpFamily (red : A →+* R) [IsLocalHom red] (hred : Function.Surjective red)
    (l : m) : ∃ g : (m → R) → GL m A, IsUpFamily red l g := by
  have (y : m → R) : ∃ a : GL m A, IsUnit (y l) →
      (map red a : Matrix m m R).col l = y ∧ (map red a : Matrix m m R).row l = y := by
    by_cases hy : IsUnit (y l)
    · obtain ⟨M, hM⟩ := exists_col_eq_and_row_eq_of_isUnit (u := y) (v := y) rfl hy
      obtain ⟨a, rfl⟩ := map_surjective red hred M
      exact ⟨a, fun _ ↦ hM⟩
    · exact ⟨1, fun h ↦ (hy h).elim⟩
  choose g hg using this
  exact ⟨g, ⟨fun y hy ↦ (hg y hy).1, fun y hy ↦ (hg y hy).2⟩⟩

end UpFamily

section UpOperator

variable {k A F R : Type*} [CommSemiring k] [CommRing A] [CommRing F] [Algebra A F] [Monoid R]
  [Fintype R] [DecidableEq R] {m : Type*} [Fintype m] [DecidableEq m] {V : Type*}
  [AddCommMonoid V] [Module k V]

/-- The operator $`\operatorname{Up} = \pi(D) \sum_y \psi(y_l) \pi(g_y)` on a representation
{lean}`π` of $`\operatorname{GL}_m(F)`, the sum over the vectors $`y` of $`m \to R` whose entry at
{lean}`l` is a unit. Here {lean}`g` is an integral family, in the application an
$`\operatorname{Up}`-family ({name}`TauCeti.ThetaLift.IsUpFamily`), and {lean}`D` an element of
$`\operatorname{GL}_m(F)`, in the application $`\operatorname{diag}(1, \ldots, 1, N^{-1})` at the
places above $`N`. -/
def upOperator (π : Representation k (GL m F) V) (D : GL m F) (l : m) (g : (m → R) → GL m A)
    (ψ : R → k) : V →ₗ[k] V :=
  π D ∘ₗ ∑ y ∈ univ.filter (fun y : m → R ↦ IsUnit (y l)),
    ψ (y l) • π (map (algebraMap A F) (g y))

theorem upOperator_apply (π : Representation k (GL m F) V) (D : GL m F) (l : m)
    (g : (m → R) → GL m A) (ψ : R → k) (φ : V) :
    upOperator π D l g ψ φ =
      π D (∑ y ∈ univ.filter (fun y : m → R ↦ IsUnit (y l)),
        ψ (y l) • π (map (algebraMap A F) (g y)) φ) := by
  simp [upOperator]

/-- $`\operatorname{Up}` commutes with the integral unit scalars, which are central. -/
theorem upOperator_map_scalar (π : Representation k (GL m F) V) (D : GL m F) (l : m)
    (g : (m → R) → GL m A) (ψ : R → k) (u : Aˣ) (φ : V) :
    upOperator π D l g ψ (π (map (algebraMap A F) (scalar m u)) φ) =
      π (map (algebraMap A F) (scalar m u)) (upOperator π D l g ψ φ) := by
  have hc (h : GL m F) (v : V) :
      π h (π (map (algebraMap A F) (scalar m u)) v) =
        π (map (algebraMap A F) (scalar m u)) (π h v) := by
    rw [← mul_apply_eq_comp, ← map_mul, map_scalar, ← GeneralLinearGroup.scalar_commute,
      map_mul, mul_apply_eq_comp]
  simp only [upOperator_apply, hc, ← map_smul, ← map_sum]

end UpOperator

/-! ### The lift law -/

section LiftLaw

variable {k A F R : Type*} [CommRing k] [CommRing A] [CommRing F] [Algebra A F] [CommRing R]
  [DecidableEq R] {m m' : Type*} [Fintype m] [DecidableEq m] [Fintype m'] [DecidableEq m']
  {V V' : Type*} [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V']

/-- A lift {lean}`L` from a representation {lean}`π` of $`\operatorname{GL}_m(F)` to a
representation {lean}`π'` of $`\operatorname{GL}_{m'}(F)`, linear in a datum $`\Psi` on the
$`m' \times m` matrices over the residue ring {lean}`R`, *obeys the lift law with factor {lean}`γ`*
if
* it is equivariant for the integral points acting through their reductions:
  $`\pi'(b) L(\Psi^{a,b})(\pi(a) \varphi) = L(\Psi) \varphi` for integral invertible $`a`, $`b`,
  where $`\Psi^{a,b}(T) = \Psi(b T a)`;
* $`\pi'(D') L(\Psi_{\mathrm{row}}) \varphi = \gamma L(\mathrm{direct})(\pi(D) \varphi)`, where
  $`\Psi_{\mathrm{row}}` is the indicator of the matrices whose row {lean}`l'` is the standard basis
  vector at {lean}`l`, and $`\mathrm{direct}` is the direct datum. -/
structure LiftLaw (red : A →+* R) (π : Representation k (GL m F) V)
    (π' : Representation k (GL m' F) V') (D : GL m F) (D' : GL m' F) (l : m) (l' : m')
    (L : (Matrix m' m R → k) →ₗ[k] V →ₗ[k] V') (γ : k) : Prop where
  equivariant (a : GL m A) (b : GL m' A) (Ψ : Matrix m' m R → k) (φ : V) :
    π' (map (algebraMap A F) b)
        (L (fun T ↦ Ψ ((map red b : Matrix m' m' R) * T * (map red a : Matrix m m R)))
          (π (map (algebraMap A F) a) φ)) = L Ψ φ
  pole (φ : V) :
    π' D' (L (lastRowDatum k l' (Pi.single l 1)) φ) = γ • L (directDatum k l l') (π D φ)

namespace LiftLaw

variable {red : A →+* R} {π : Representation k (GL m F) V} {π' : Representation k (GL m' F) V'}
  {D : GL m F} {D' : GL m' F} {l : m} {l' : m'} {L : (Matrix m' m R → k) →ₗ[k] V →ₗ[k] V'}
  {γ : k}

/-- The lift law for an integral point of the source alone. -/
theorem apply_mul_right (hL : LiftLaw red π π' D D' l l' L γ) (a : GL m A)
    (Ψ : Matrix m' m R → k) (φ : V) :
    L (fun T ↦ Ψ (T * (map red a : Matrix m m R))) (π (map (algebraMap A F) a) φ) = L Ψ φ := by
  simpa using hL.equivariant a 1 Ψ φ

/-- The lift law for an integral point of the target alone. -/
theorem map_apply_mul_left (hL : LiftLaw red π π' D D' l l' L γ) (b : GL m' A)
    (Ψ : Matrix m' m R → k) (φ : V) :
    π' (map (algebraMap A F) b) (L (fun T ↦ Ψ ((map red b : Matrix m' m' R) * T)) φ) =
      L Ψ φ := by
  simpa using hL.equivariant 1 b Ψ φ

/-- The lift by the indicator of a column {lean}`l` equal to the column {lean}`l'` of the reduction
of {lean}`b` is the direct lift moved by {lean}`b`. -/
theorem apply_lastColDatum_col (hL : LiftLaw red π π' D D' l l' L γ) (b : GL m' A) (φ : V) :
    L (lastColDatum k l ((map red b : Matrix m' m' R).col l')) φ =
      π' (map (algebraMap A F) b) (L (directDatum k l l') φ) := by
  rw [← hL.map_apply_mul_left b (lastColDatum k l _) φ, ← mulVec_single_one, directDatum_def]
  simp_rw [lastColDatum_mul_left k l (map red b).isUnit]

/-- The lift by the indicator of a row {lean}`l'` equal to the row {lean}`l` of the reduction of
{lean}`a` is the lift by $`\Psi_{\mathrm{row}}` after {lean}`a`. -/
theorem apply_lastRowDatum_row (hL : LiftLaw red π π' D D' l l' L γ) (a : GL m A) (φ : V) :
    L (lastRowDatum k l' ((map red a : Matrix m m R).row l)) φ =
      L (lastRowDatum k l' (Pi.single l 1)) (π (map (algebraMap A F) a) φ) := by
  rw [← hL.apply_mul_right a (lastRowDatum k l' _) φ, ← single_one_vecMul]
  simp_rw [lastRowDatum_mul_right k l' (map red a).isUnit]

/-- After an integral point {lean}`a`, the lift by {name}`charDatum` at the column {lean}`l` of the
reduction of {lean}`a` is the lift by the mirror datum. -/
theorem apply_charDatum_col (hL : LiftLaw red π π' D D' l l' L γ) (ψ : R → k) (a : GL m A)
    (φ : V) :
    L (charDatum ψ l' ((map red a : Matrix m m R).col l)) (π (map (algebraMap A F) a) φ) =
      L (mirrorDatum ψ l l') φ := by
  rw [← hL.apply_mul_right a (mirrorDatum ψ l l') φ]
  simp_rw [mirrorDatum_mul_right]

/-- Lifts commute with the integral unit scalars. -/
theorem apply_map_scalar (hL : LiftLaw red π π' D D' l l' L γ) (u : Aˣ) (Ψ : Matrix m' m R → k)
    (φ : V) :
    L Ψ (π (map (algebraMap A F) (scalar m u)) φ) =
      π' (map (algebraMap A F) (scalar m' u)) (L Ψ φ) := by
  have h := hL.equivariant (scalar m u) (scalar m' u⁻¹) Ψ φ
  have hT (T : Matrix m' m R) :
      (map red (scalar m' u⁻¹) : Matrix m' m' R) * T * (map red (scalar m u) : Matrix m m R) =
        T := by
    simp only [map_scalar, coe_scalar, Matrix.scalar_apply, ← smul_eq_diagonal_mul,
      ← smul_eq_mul_diagonal, smul_smul]
    simp [← map_mul]
  simp only [hT] at h
  have h1 : map (algebraMap A F) (scalar m' u) * map (algebraMap A F) (scalar m' u⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one]
  rw [← h, ← mul_apply_eq_comp, ← map_mul, h1, map_one, one_apply_eq_self]

end LiftLaw

end LiftLaw

/-! ### Ramified vectors -/

section Ramified

variable {k A F P 𝔽 : Type*} [CommRing k] [CommRing A] [CommRing F] [Algebra A F] [CommRing 𝔽]
  {m m' : Type*} [Fintype m] [DecidableEq m] [Fintype m'] [DecidableEq m']
  {V V' : Type*} [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V']

/-- A vector {lean}`φ` of a representation {lean}`π` of $`\operatorname{GL}_m(F)` is _ramified_ for
the reduction {lean}`red : A →+* (P → 𝔽)` if, for every place $`w \in P`,
$`\varphi = \psi - \pi(x) \psi` for a vector $`\psi` and an integral unit scalar $`x` whose
reduction is $`1` at every place other than $`w`. -/
def IsRamified (red : A →+* (P → 𝔽)) (π : Representation k (GL m F) V) (φ : V) : Prop :=
  ∀ w : P, ∃ (u : Aˣ) (ψ : V), (∀ w' ≠ w, red u w' = 1) ∧
    φ = ψ - π (map (algebraMap A F) (scalar m u)) ψ

/-- The defining property of a ramified vector. -/
theorem isRamified_iff {red : A →+* (P → 𝔽)} {π : Representation k (GL m F) V} {φ : V} :
    IsRamified red π φ ↔ ∀ w : P, ∃ (u : Aˣ) (ψ : V), (∀ w' ≠ w, red u w' = 1) ∧
      φ = ψ - π (map (algebraMap A F) (scalar m u)) ψ :=
  Iff.rfl

/-- $`\operatorname{Up}` keeps ramified vectors ramified. -/
theorem IsRamified.upOperator [Fintype P] [DecidableEq P] [Fintype 𝔽] [DecidableEq 𝔽]
    {red : A →+* (P → 𝔽)} {π : Representation k (GL m F) V}
    {φ : V} (hφ : IsRamified red π φ) (D : GL m F) (l : m) (g : (m → P → 𝔽) → GL m A)
    (ψ : (P → 𝔽) → k) : IsRamified red π (ThetaLift.upOperator π D l g ψ φ) := by
  intro w
  obtain ⟨u, ψ', hu, rfl⟩ := hφ w
  exact ⟨u, ThetaLift.upOperator π D l g ψ ψ', hu, by rw [map_sub, upOperator_map_scalar]⟩

/-- The powers of $`\operatorname{Up}` keep ramified vectors ramified. -/
theorem IsRamified.upOperator_pow [Fintype P] [DecidableEq P] [Fintype 𝔽] [DecidableEq 𝔽]
    {red : A →+* (P → 𝔽)} {π : Representation k (GL m F) V}
    {φ : V} (hφ : IsRamified red π φ) (D : GL m F) (l : m) (g : (m → P → 𝔽) → GL m A)
    (ψ : (P → 𝔽) → k) (q : ℕ) : IsRamified red π ((ThetaLift.upOperator π D l g ψ ^ q) φ) := by
  induction q with
  | zero => simpa using hφ
  | succ q ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact ih.upOperator _ _ _ _

/-- Lifts keep ramified vectors ramified. -/
theorem LiftLaw.isRamified_apply [Fintype P] [DecidableEq 𝔽] {red : A →+* (P → 𝔽)}
    {π : Representation k (GL m F) V} {π' : Representation k (GL m' F) V'} {D : GL m F}
    {D' : GL m' F} {l : m} {l' : m'} {L : (Matrix m' m (P → 𝔽) → k) →ₗ[k] V →ₗ[k] V'} {γ : k}
    {φ : V} (hL : LiftLaw red π π' D D' l l' L γ) (hφ : IsRamified red π φ)
    (Ψ : Matrix m' m (P → 𝔽) → k) : IsRamified red π' (L Ψ φ) := by
  intro w
  obtain ⟨u, ψ, hu, rfl⟩ := hφ w
  exact ⟨u, L Ψ ψ, hu, by rw [map_sub, hL.apply_map_scalar]⟩

end Ramified

/-! ### The lift laws at the places $`P` -/

section Places

variable {k A F P 𝔽 : Type*} [CommRing k] [CommRing A] [CommRing F] [Algebra A F] [Field 𝔽]
  {m m' : Type*} [Fintype m] [DecidableEq m] [Fintype m'] [DecidableEq m']
  {V V' : Type*} [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V']
  [Fintype P] [DecidableEq P] [Fintype 𝔽] [DecidableEq 𝔽]

omit [Fintype m] [DecidableEq m] [DecidableEq m'] [Fintype 𝔽] in
variable (k) in
/-- The indicator of a column {lean}`z` that vanishes at the place {lean}`w` is invariant under the
scalings at {lean}`w`. -/
theorem lastColDatum_mulSingle_smul (l : m) {z : m' → P → 𝔽} {w : P} (hz : ∀ i, z i w = 0)
    {t : 𝔽} (ht : t ≠ 0) (T : Matrix m' m (P → 𝔽)) :
    lastColDatum k l z ((Pi.mulSingle w t : P → 𝔽) • T) = lastColDatum k l z T := by
  simp only [lastColDatum_apply]
  congr 1
  simp only [eq_iff_iff, funext_iff, col_apply]
  refine forall_congr' fun i ↦ forall_congr' fun w' ↦ ?_
  by_cases h : w' = w
  · subst h
    simp [hz, ht]
  · simp [h]

namespace LiftLaw

variable {red : A →+* (P → 𝔽)} {π : Representation k (GL m F) V}
  {π' : Representation k (GL m' F) V'} {D : GL m F} {D' : GL m' F} {l : m} {l' : m'}
  {L : (Matrix m' m (P → 𝔽) → k) →ₗ[k] V →ₗ[k] V'} {γ : k} {φ : V}

omit [Fintype 𝔽] in
/-- On a ramified vector, a lift kills every datum that is invariant under the scalings at one
place. -/
theorem apply_eq_zero_of_isRamified (hL : LiftLaw red π π' D D' l l' L γ)
    (hφ : IsRamified red π φ) (w : P) {Ψ : Matrix m' m (P → 𝔽) → k}
    (hΨ : ∀ t : 𝔽, t ≠ 0 → ∀ T, Ψ ((Pi.mulSingle w t : P → 𝔽) • T) = Ψ T) : L Ψ φ = 0 := by
  obtain ⟨u, ψ, hu, rfl⟩ := hφ w
  have hred : red u = Pi.mulSingle w (red u w) := by
    ext w'
    by_cases h : w' = w
    · subst h
      simp
    · simp [h, hu w' h]
  have hne : red u w ≠ 0 := (Pi.isUnit_iff.1 (u.isUnit.map red) w).ne_zero
  have hT (T : Matrix m' m (P → 𝔽)) :
      T * (map red (scalar m u) : Matrix m m (P → 𝔽)) =
        (Pi.mulSingle w (red u w) : P → 𝔽) • T := by
    rw [map_scalar, coe_scalar, Units.coe_map, MonoidHom.coe_ofClass, ← hred,
      Matrix.scalar_apply, smul_eq_mul_diagonal]
  rw [map_sub, sub_eq_zero, ← hL.apply_mul_right (scalar m u) Ψ ψ]
  simp only [hT, hΨ _ hne]

/-- On a ramified vector, a lift kills every function of the entry $`(l', l)` that vanishes where
that entry is a unit. -/
theorem apply_ite_isUnit_zero_eq_zero (hL : LiftLaw red π π' D D' l l' L γ)
    (hφ : IsRamified red π φ) (f : (P → 𝔽) → k) :
    L (fun T ↦ if IsUnit (T l' l) then 0 else f (T l' l)) φ = 0 := by
  classical
  have hunit (c : P → 𝔽) : IsUnit c ↔ ¬ ∃ w, c w = 0 := by
    simp [Pi.isUnit_iff, isUnit_iff_ne_zero]
  -- split the datum along a place where the entry `(l', l)` vanishes
  let θ (w : P) (c : P → 𝔽) : k :=
    if h : ∃ w, c w = 0 then (if h.choose = w then f c else 0) else 0
  have hθ (w : P) (c : P → 𝔽) (hc : c w ≠ 0) : θ w c = 0 := by
    simp only [θ]
    split_ifs with h h'
    · exact (hc (h' ▸ h.choose_spec)).elim
    · rfl
    · rfl
  have hsum : (fun T : Matrix m' m (P → 𝔽) ↦ if IsUnit (T l' l) then 0 else f (T l' l)) =
      ∑ w, fun T ↦ θ w (T l' l) := by
    ext T
    rw [Finset.sum_apply]
    by_cases h : ∃ w, T l' l w = 0
    · have hT : ¬IsUnit (T l' l) := by rw [hunit]; exact not_not.2 h
      simp [θ, h, hT]
    · have hT : IsUnit (T l' l) := (hunit _).2 h
      simp [θ, h, hT]
  rw [hsum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun w _ ↦ hL.apply_eq_zero_of_isRamified hφ w fun t ht T ↦ ?_
  simp only [Matrix.smul_apply, smul_eq_mul]
  by_cases hc : T l' l w = 0
  · congr 1
    ext w'
    by_cases h : w' = w
    · subst h
      simp [hc]
    · simp [h]
  · rw [hθ w _ hc, hθ w _ (by simpa [ht] using hc)]

/-- On a ramified vector, the mirror datum may be restricted to the matrices whose entry
$`(l', l)` is a unit. -/
theorem apply_mirrorDatum (hL : LiftLaw red π π' D D' l l' L γ) (hφ : IsRamified red π φ)
    (ψ : (P → 𝔽) → k) :
    L (mirrorDatum ψ l l') φ = L (fun T ↦ if IsUnit (T l' l) then ψ (T l' l) else 0) φ := by
  have h : mirrorDatum ψ l l' = (fun T ↦ if IsUnit (T l' l) then ψ (T l' l) else 0) +
      fun T ↦ if IsUnit (T l' l) then 0 else ψ (T l' l) := by
    ext T
    simp only [mirrorDatum_apply, Pi.add_apply]
    split_ifs <;> simp
  rw [h, map_add, LinearMap.add_apply, hL.apply_ite_isUnit_zero_eq_zero hφ, add_zero]

/-- *The mirror lift as $`\operatorname{Up}` after the direct lift.* On a ramified vector,
$`\pi'(D') L(\mathrm{mirror}) \varphi = \operatorname{Up}(L(\mathrm{direct}) \varphi)`, for any
$`\operatorname{Up}`-family {lean}`g'` of the target. -/
theorem mirrorDatum_eq_upOperator_directDatum (hL : LiftLaw red π π' D D' l l' L γ)
    {g' : (m' → P → 𝔽) → GL m' A} (hg' : IsUpFamily red l' g') (hφ : IsRamified red π φ)
    (ψ : (P → 𝔽) → k) :
    π' D' (L (mirrorDatum ψ l l') φ) = upOperator π' D' l' g' ψ (L (directDatum k l l') φ) := by
  rw [hL.apply_mirrorDatum hφ, ← sum_smul_lastColDatum (R := P → 𝔽) ψ l l', upOperator_apply]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have h := hL.apply_lastColDatum_col (g' z) φ
  rw [hg'.col_eq z (mem_filter.1 hz).2] at h
  rw [h]

/-- *$`\operatorname{Up}` after the mirror lift.* On a ramified vector,
$`\pi'(D') L(\mathrm{mirror}) \varphi = \gamma \cdot L(\mathrm{direct})(\operatorname{Up} \varphi)`,
for any $`\operatorname{Up}`-family {lean}`g` of the source. -/
theorem mirrorDatum_eq_smul_directDatum_upOperator (hL : LiftLaw red π π' D D' l l' L γ)
    {g : (m → P → 𝔽) → GL m A} (hg : IsUpFamily red l g) (hφ : IsRamified red π φ)
    (ψ : (P → 𝔽) → k) :
    π' D' (L (mirrorDatum ψ l l') φ) = γ • L (directDatum k l l') (upOperator π D l g ψ φ) := by
  rw [upOperator_apply, ← hL.pole, hL.apply_mirrorDatum hφ,
    ← sum_smul_lastRowDatum (R := P → 𝔽) ψ l l']
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  have h := hL.apply_lastRowDatum_row (g y) φ
  rw [hg.row_eq y (mem_filter.1 hy).2] at h
  rw [h]

/-- *$`\operatorname{Up}` passes through a direct lift at the cost {lean}`γ`.* On a ramified vector,
$`\operatorname{Up}(L(\mathrm{direct}) \varphi) = \gamma \cdot L(\mathrm{direct})(\operatorname{Up} \varphi)`.
-/
theorem upOperator_directDatum (hL : LiftLaw red π π' D D' l l' L γ)
    {g : (m → P → 𝔽) → GL m A} {g' : (m' → P → 𝔽) → GL m' A} (hg : IsUpFamily red l g)
    (hg' : IsUpFamily red l' g') (hφ : IsRamified red π φ) (ψ : (P → 𝔽) → k) :
    upOperator π' D' l' g' ψ (L (directDatum k l l') φ) =
      γ • L (directDatum k l l') (upOperator π D l g ψ φ) := by
  rw [← hL.mirrorDatum_eq_upOperator_directDatum hg' hφ,
    hL.mirrorDatum_eq_smul_directDatum_upOperator hg hφ]

end LiftLaw

end Places

/-! ### Glued double lifts -/

section Glued

variable {k F R : Type*} [CommRing k] [CommRing F] [Mul R] [AddCommMonoid R] [Fintype R]
  [DecidableEq R] {m m' m'' : Type*} [Fintype m'] [DecidableEq m'] [Fintype m''] [DecidableEq m'']
  {V V' V'' : Type*} [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V']
  [AddCommGroup V''] [Module k V'']

/-- The glued double lift
$`\pi''(D'') \sum_y L'(\operatorname{charDatum}(\psi, l'', y)) \circ L(\operatorname{lastColDatum}(l, y))`
of two lifts $`L : V \to V'` and $`L' : V' \to V''`, the sum over all vectors $`y` of $`m' \to R`.
-/
def gluedLift (π'' : Representation k (GL m'' F) V'') (D'' : GL m'' F)
    (L : (Matrix m' m R → k) →ₗ[k] V →ₗ[k] V') (L' : (Matrix m'' m' R → k) →ₗ[k] V' →ₗ[k] V'')
    (ψ : R → k) (l : m) (l'' : m'') : V →ₗ[k] V'' :=
  π'' D'' ∘ₗ ∑ y : m' → R, L' (charDatum ψ l'' y) ∘ₗ L (lastColDatum k l y)

theorem gluedLift_apply (π'' : Representation k (GL m'' F) V'') (D'' : GL m'' F)
    (L : (Matrix m' m R → k) →ₗ[k] V →ₗ[k] V') (L' : (Matrix m'' m' R → k) →ₗ[k] V' →ₗ[k] V'')
    (ψ : R → k) (l : m) (l'' : m'') (φ : V) :
    gluedLift π'' D'' L L' ψ l l'' φ =
      π'' D'' (∑ y : m' → R, L' (charDatum ψ l'' y) (L (lastColDatum k l y) φ)) := by
  simp [gluedLift]

end Glued

section GluedPlaces

variable {k A F P 𝔽 : Type*} [CommRing k] [CommRing A] [CommRing F] [Algebra A F] [Field 𝔽]
  [Fintype P] [DecidableEq P] [Fintype 𝔽] [DecidableEq 𝔽]
  {m m' m'' : Type*} [Fintype m] [DecidableEq m] [Fintype m'] [DecidableEq m'] [Fintype m'']
  [DecidableEq m'']
  {V V' V'' : Type*} [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V']
  [AddCommGroup V''] [Module k V'']
  {red : A →+* (P → 𝔽)} {π : Representation k (GL m F) V} {π' : Representation k (GL m' F) V'}
  {π'' : Representation k (GL m'' F) V''} {D : GL m F} {D' : GL m' F} {D'' : GL m'' F} {l : m}
  {l' : m'} {l'' : m''} {L : (Matrix m' m (P → 𝔽) → k) →ₗ[k] V →ₗ[k] V'}
  {L' : (Matrix m'' m' (P → 𝔽) → k) →ₗ[k] V' →ₗ[k] V''} {γ γ' : k} {φ : V}

/-- *A glued double lift is a scalar times two direct lifts after $`\operatorname{Up}`.* For lifts
obeying the lift laws with factors {lean}`γ` and {lean}`γ'`, a ramified vector {lean}`φ` and an
$`\operatorname{Up}`-family {lean}`g` of the source,
$`\pi''(D'') \sum_y L'(\mathrm{char}_y) L(\mathrm{lastCol}_y) \varphi = (\#\mathrm{prim} \cdot \gamma' \gamma) \cdot L'(\mathrm{direct}) L(\mathrm{direct})(\operatorname{Up} \varphi)`,
where $`\#\mathrm{prim}` is the number of vectors of $`m' \to P \to \mathbb{F}` nonzero at every
place. -/
theorem LiftLaw.gluedLift_apply_eq_smul [IsLocalHom red] (hred : Function.Surjective red)
    (hL : LiftLaw red π π' D D' l l' L γ) (hL' : LiftLaw red π' π'' D' D'' l' l'' L' γ')
    {g : (m → P → 𝔽) → GL m A} (hg : IsUpFamily red l g) (hφ : IsRamified red π φ)
    (ψ : (P → 𝔽) → k) :
    gluedLift π'' D'' L L' ψ l l'' φ =
      ((#(piNonzeroVectors m' P 𝔽) : k) * γ' * γ) •
        L' (directDatum k l' l'') (L (directDatum k l l') (upOperator π D l g ψ φ)) := by
  obtain ⟨g', hg'⟩ := exists_isUpFamily red hred l'
  have hterm (y : m' → P → 𝔽) :
      L' (charDatum ψ l'' y) (L (lastColDatum k l y) φ) =
        if y ∈ piNonzeroVectors m' P 𝔽 then
          L' (mirrorDatum ψ l' l'') (L (directDatum k l l') φ) else 0 := by
    split_ifs with hy
    · -- a column nonzero at every place is the column of an integral invertible matrix `b`
      obtain ⟨b, hb⟩ := exists_map_col_eq_of_mem_piNonzeroVectors red hred hy l'
      rw [← hb, hL.apply_lastColDatum_col, hL'.apply_charDatum_col]
    · -- a column vanishing at a place `w` gives a datum invariant under the scalings at `w`
      obtain ⟨w, hw⟩ : ∃ w, ∀ i, y i w = 0 := by simpa using hy
      rw [hL.apply_eq_zero_of_isRamified hφ w fun t ht T ↦
        lastColDatum_mulSingle_smul k l hw ht T, map_zero]
  rw [gluedLift_apply, Finset.sum_congr rfl fun y _ ↦ hterm y, Finset.sum_ite_mem, univ_inter,
    sum_const, ← Nat.cast_smul_eq_nsmul k]
  simp only [map_smul,
    hL'.mirrorDatum_eq_smul_directDatum_upOperator hg' (hL.isRamified_apply hφ _),
    hL.upOperator_directDatum hg hg' hφ, smul_smul, mul_assoc]

end GluedPlaces

/-! ### Chains of lifts -/

section Chain

variable {k F R : Type*} [CommRing k] [CommRing F] [DecidableEq R]
  {m : ℕ → Type*} [∀ j, Fintype (m j)] [∀ j, DecidableEq (m j)]
  {V : ℕ → Type*} [∀ j, AddCommGroup (V j)] [∀ j, Module k (V j)]

section Direct

variable [Zero R] [One R]

/-- The composite $`L_{n-1}(\mathrm{direct}) \circ \cdots \circ L_0(\mathrm{direct})` of the first
{lean}`n` lifts of a chain, each with its direct datum. -/
def directChain (L : ∀ j, (Matrix (m (j + 1)) (m j) R → k) →ₗ[k] V j →ₗ[k] V (j + 1))
    (l : ∀ j, m j) : ∀ n, V 0 →ₗ[k] V n
  | 0 => LinearMap.id
  | n + 1 => L n (directDatum k (l n) (l (n + 1))) ∘ₗ directChain L l n

@[simp]
theorem directChain_zero (L : ∀ j, (Matrix (m (j + 1)) (m j) R → k) →ₗ[k] V j →ₗ[k] V (j + 1))
    (l : ∀ j, m j) : directChain L l 0 = LinearMap.id :=
  (rfl)

@[simp]
theorem directChain_succ (L : ∀ j, (Matrix (m (j + 1)) (m j) R → k) →ₗ[k] V j →ₗ[k] V (j + 1))
    (l : ∀ j, m j) (n : ℕ) :
    directChain L l (n + 1) = L n (directDatum k (l n) (l (n + 1))) ∘ₗ directChain L l n :=
  (rfl)

end Direct

variable [Mul R] [AddCommMonoid R] [Fintype R]

/-- The composite of the first {lean}`p` glued double lifts of a chain, the double lift $`i` being
$`d_i \cdot \pi(D) \sum_y L_{2i+1}(\operatorname{charDatum}(\psi, y)) \circ L_{2i}(\operatorname{lastColDatum}(y))`
from $`V_{2i}` to $`V_{2i+2}` ({name}`TauCeti.ThetaLift.gluedLift`). -/
def gluedChain (π : ∀ j, Representation k (GL (m j) F) (V j)) (D : ∀ j, GL (m j) F)
    (L : ∀ j, (Matrix (m (j + 1)) (m j) R → k) →ₗ[k] V j →ₗ[k] V (j + 1)) (l : ∀ j, m j)
    (ψ : R → k) (d : ℕ → k) : ∀ p, V 0 →ₗ[k] V (2 * p)
  | 0 => LinearMap.id
  | p + 1 => d p • gluedLift (π (2 * p + 1 + 1)) (D (2 * p + 1 + 1)) (L (2 * p)) (L (2 * p + 1))
      ψ (l (2 * p)) (l (2 * p + 1 + 1)) ∘ₗ gluedChain π D L l ψ d p

@[simp]
theorem gluedChain_zero (π : ∀ j, Representation k (GL (m j) F) (V j)) (D : ∀ j, GL (m j) F)
    (L : ∀ j, (Matrix (m (j + 1)) (m j) R → k) →ₗ[k] V j →ₗ[k] V (j + 1)) (l : ∀ j, m j)
    (ψ : R → k) (d : ℕ → k) : gluedChain π D L l ψ d 0 = LinearMap.id :=
  (rfl)

@[simp]
theorem gluedChain_succ (π : ∀ j, Representation k (GL (m j) F) (V j)) (D : ∀ j, GL (m j) F)
    (L : ∀ j, (Matrix (m (j + 1)) (m j) R → k) →ₗ[k] V j →ₗ[k] V (j + 1)) (l : ∀ j, m j)
    (ψ : R → k) (d : ℕ → k) (p : ℕ) :
    gluedChain π D L l ψ d (p + 1) =
      d p • gluedLift (π (2 * p + 1 + 1)) (D (2 * p + 1 + 1)) (L (2 * p)) (L (2 * p + 1)) ψ
        (l (2 * p)) (l (2 * p + 1 + 1)) ∘ₗ gluedChain π D L l ψ d p :=
  (rfl)

end Chain

/-! ### Expanding a chain of glued theta lifts

Choose one residue vector in the middle space of each double lift. With the choices fixed,
the chain is a composition of single-datum lifts and translations, with no residue sums left.
Summing over the tuples of choices recovers the glued chain, with its common scalar factored out.
This expansion allows bounds on individual chains to be combined, with multiplicity controlled
by the ranks of the middle spaces rather than the ranks of the spaces of matrices.

The expansion and its count are the finite residue calculation in
[New/UpperBound/Divisibility/ChainDatumExpansion.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Divisibility/ChainDatumExpansion.lean)
of lsernau/grh-lean (commit 72fead1), the source's lemma expanding glued tensors as a sum of
translates and the source's counting lemma for gluing classes (here
{forward}`TauCeti.ThetaLift.card_gluingClasses_le`).
-/

section GluingExpansion

/-- A gluing class chooses one vector with entries in {lean}`R` in the middle space of each of the
first {lean}`p` double lifts, whose middle index types are $`m(2 \cdot i + 1)`. -/
abbrev GluingClasses (R : Type*) (m : ℕ → Type*) (p : ℕ) := ∀ i : Fin p, m (2 * i + 1) → R

variable {k F R : Type*} [CommRing F] [Mul R] [AddCommMonoid R] [DecidableEq R]
  {m : ℕ → Type*} [∀ j, Fintype (m j)] [∀ j, DecidableEq (m j)] {V : ℕ → Type*}

section Summand

variable [Semiring k] [∀ j, AddCommMonoid (V j)] [∀ j, Module k (V j)]
  (π : ∀ j, Representation k (GL (m j) F) (V j)) (D : ∀ j, GL (m j) F)
  (L : ∀ j, (Matrix (m (j + 1)) (m j) R → k) → (V j →ₗ[k] V (j + 1)))
  (l : ∀ j, m j) (ψ : R → k)

/-- The summand of a glued chain with a specified residue vector at each middle space.
The scalar factors of the double lifts are not included. -/
def gluedChainSummand (p : ℕ) (y : GluingClasses R m p) : V 0 →ₗ[k] V (2 * p) :=
  Fin.dfoldl p (fun i ↦ V 0 →ₗ[k] V (2 * (i : ℕ)))
    (fun i acc ↦ π (2 * i + 2) (D (2 * i + 2)) ∘ₗ
      L (2 * i + 1) (charDatum ψ (l (2 * i + 2)) (y i)) ∘ₗ
      L (2 * i) (lastColDatum k (l (2 * i)) (y i)) ∘ₗ acc) LinearMap.id

/-- The chain summand with no double lifts is the identity. -/
@[simp]
theorem gluedChainSummand_zero (y : GluingClasses R m 0) :
    gluedChainSummand π D L l ψ 0 y = LinearMap.id := by
  rw [gluedChainSummand, Fin.dfoldl_zero]

/-- Appending a residue vector appends the corresponding pair of single lifts and the
translation on the final space. -/
@[simp]
theorem gluedChainSummand_succ (p : ℕ) (y : GluingClasses R m (p + 1)) :
    gluedChainSummand π D L l ψ (p + 1) y =
      π (2 * p + 2) (D (2 * p + 2)) ∘ₗ
        L (2 * p + 1) (charDatum ψ (l (2 * p + 2)) (y (Fin.last p))) ∘ₗ
        L (2 * p) (lastColDatum k (l (2 * p)) (y (Fin.last p))) ∘ₗ
        gluedChainSummand π D L l ψ p (Fin.init y) := by
  -- The shorter fold uses the prefix `Fin.init y`, i.e. `fun i ↦ y i.castSucc`.
  exact Fin.dfoldl_succ_last (α := fun i ↦ V 0 →ₗ[k] V (2 * (i : ℕ))) _ _

end Summand

section Expansion

variable [CommRing k] [Fintype R] [∀ j, AddCommGroup (V j)] [∀ j, Module k (V j)]
  (π : ∀ j, Representation k (GL (m j) F) (V j)) (D : ∀ j, GL (m j) F)
  (L : ∀ j, (Matrix (m (j + 1)) (m j) R → k) →ₗ[k] V j →ₗ[k] V (j + 1))
  (l : ∀ j, m j) (ψ : R → k)

/-- Expanding the residue sum in each glued double lift gives one term per tuple of middle
residue vectors, with the product of the double-lift scalars common to all terms. -/
theorem gluedChain_eq_smul_sum_gluedChainSummand (d : ℕ → k) (p : ℕ) :
    gluedChain π D L l ψ d p =
      (∏ i ∈ range p, d i) • ∑ y, gluedChainSummand π D (fun j T ↦ L j T) l ψ p y := by
  classical
  induction p with
  | zero => simp
  | succ p ih =>
    ext v
    -- Separate the last residue vector from the choices in the earlier double lifts.
    rw [gluedChain_succ, prod_range_succ, ih]
    calc
      _ = ((∏ i ∈ range p, d i) * d p) •
          ∑ y : GluingClasses R m p, ∑ z : m (2 * p + 1) → R,
            gluedChainSummand π D (fun j T ↦ L j T) l ψ (p + 1) (Fin.snoc y z) v := by
        simp only [gluedChainSummand_succ, Fin.snoc_last, Fin.init_snoc, LinearMap.sum_apply,
          LinearMap.smul_apply, LinearMap.comp_apply, gluedLift_apply, map_smul, map_sum,
          smul_smul, Finset.smul_sum, mul_comm (∏ i ∈ range p, d i)]
      _ = _ := by
        rw [LinearMap.smul_apply, LinearMap.sum_apply, ← (Fin.snocEquiv _).sum_comp]
        simp only [Fintype.sum_prod_type_right, Fin.snocEquiv_apply]
        -- The two `Fin.snoc` terms use the same residue family: casting a prefix index
        -- with `Fin.castSucc` preserves its value, and `Fin.last p` has value `p`.
        rfl

end Expansion

end GluingExpansion

/-! The number of gluing classes, with no section variables. -/

section GluingCount

/-- The exact number of terms in the residue expansion is the residue cardinality raised to
the sum of the finite middle ranks, using {name}`Nat.card` (zero on infinite types). -/
theorem card_gluingClasses_eq_pow_sum {R : Type*} (m : ℕ → Type*) (p : ℕ)
    [∀ i : Fin p, Finite (m (2 * i + 1))] :
    Nat.card (GluingClasses R m p) = Nat.card R ^ (∑ i : Fin p, Nat.card (m (2 * i + 1))) := by
  rw [GluingClasses, Nat.card_pi]
  simp only [Nat.card_fun, Finset.prod_pow_eq_pow_sum]

/-- A uniform bound {lean}`n` on the middle ranks of {lean}`p` double lifts bounds {name}`Nat.card`
of the gluing classes by {lean}`(max 1 (Nat.card R)) ^ (p * n)`. {name}`Nat.card` is zero on
infinite types, so this counts the gluing classes only when there are finitely many (for instance
when {lean}`R` and the middle ranks are finite). The base is {lean}`Nat.card R` for a finite
nonempty residue type and $`1` when {lean}`Nat.card R` is zero. -/
theorem card_gluingClasses_le {R : Type*} (m : ℕ → Type*) {p n : ℕ}
    (hm : ∀ i : Fin p, Nat.card (m (2 * i + 1)) ≤ n) :
    Nat.card (GluingClasses R m p) ≤ max 1 (Nat.card R) ^ (p * n) := by
  have hsum : (∑ i : Fin p, Nat.card (m (2 * i + 1))) ≤ p * n := by
    simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul univ _ n (fun i _ ↦ hm i)
  rw [GluingClasses, Nat.card_pi]
  calc
    _ ≤ ∏ i : Fin p, max 1 (Nat.card R) ^ Nat.card (m (2 * i + 1)) := by
      apply Finset.prod_le_prod
      intro i _
      exact TauCeti.natCard_fun_le.trans (Nat.pow_le_pow_left (le_max_right _ _) _)
    _ ≤ _ := by
      rw [Finset.prod_pow_eq_pow_sum]
      exact Nat.pow_le_pow_right (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)) hsum

/-- For residue vectors with entries in $`P \to \mathbb{F}`, a uniform bound {lean}`n` on the middle
ranks gives at most {forward_lean}`#𝔽 ^ (#P * p * n)` gluing classes for {lean}`p` double lifts. All
cardinalities are {name}`Nat.card`, so the inequality also holds for infinite index types. -/
theorem card_gluingClasses_fun_le {P 𝔽 : Type*} [Finite 𝔽] [Nonempty 𝔽]
    (m : ℕ → Type*) {p n : ℕ} (hm : ∀ i : Fin p, Nat.card (m (2 * i + 1)) ≤ n) :
    Nat.card (GluingClasses (P → 𝔽) m p) ≤ Nat.card 𝔽 ^ (Nat.card P * p * n) := by
  have hbase : max 1 (Nat.card (P → 𝔽)) ≤ Nat.card 𝔽 ^ Nat.card P :=
    max_le (pow_pos Nat.card_pos _) TauCeti.natCard_fun_le
  simpa only [← pow_mul, mul_assoc] using
    (card_gluingClasses_le (R := P → 𝔽) m hm).trans (Nat.pow_le_pow_left hbase (p * n))

end GluingCount

section ChainPlaces

variable {k A F P 𝔽 : Type*} [CommRing k] [CommRing A] [CommRing F] [Algebra A F] [Field 𝔽]
  [Fintype P] [DecidableEq P] [Fintype 𝔽] [DecidableEq 𝔽]
  {m : ℕ → Type*} [∀ j, Fintype (m j)] [∀ j, DecidableEq (m j)]
  {V : ℕ → Type*} [∀ j, AddCommGroup (V j)] [∀ j, Module k (V j)]
  {red : A →+* (P → 𝔽)} {π : ∀ j, Representation k (GL (m j) F) (V j)} {D : ∀ j, GL (m j) F}
  {l : ∀ j, m j} {L : ∀ j, (Matrix (m (j + 1)) (m j) (P → 𝔽) → k) →ₗ[k] V j →ₗ[k] V (j + 1)}
  {γ : ℕ → k} {φ : V 0}

omit [DecidableEq P] [Fintype 𝔽] in
/-- The first {lean}`n` direct lifts keep ramified vectors ramified if these lifts obey the lift
laws. -/
theorem isRamified_directChain (n : ℕ)
    (hL : ∀ j < n, LiftLaw red (π j) (π (j + 1)) (D j) (D (j + 1)) (l j) (l (j + 1)) (L j) (γ j))
    (hφ : IsRamified red (π 0) φ) : IsRamified red (π n) (directChain L l n φ) := by
  induction n with
  | zero => simpa using hφ
  | succ n ih =>
    simpa using (hL n n.lt_succ_self).isRamified_apply
      (ih fun j hj ↦ hL j (Nat.lt_succ_of_lt hj)) _

/-- *$`\operatorname{Up}` passes through a chain of direct lifts.* On a ramified vector,
$`\operatorname{Up}` after the first {lean}`n` direct lifts is $`\gamma_0 \cdots \gamma_{n-1}` times
the chain after $`\operatorname{Up}`, for $`\operatorname{Up}`-families $`G(j)` at levels $`0`
through {lean}`n`. -/
theorem upOperator_directChain (n : ℕ)
    (hL : ∀ j < n, LiftLaw red (π j) (π (j + 1)) (D j) (D (j + 1)) (l j) (l (j + 1)) (L j) (γ j))
    {G : ∀ j, (m j → P → 𝔽) → GL (m j) A} (hG : ∀ j ≤ n, IsUpFamily red (l j) (G j))
    (hφ : IsRamified red (π 0) φ) (ψ : (P → 𝔽) → k) :
    upOperator (π n) (D n) (l n) (G n) ψ (directChain L l n φ) =
      (∏ j ∈ range n, γ j) • directChain L l n (upOperator (π 0) (D 0) (l 0) (G 0) ψ φ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hprefix (j : ℕ) (hj : j < n) := hL j (Nat.lt_succ_of_lt hj)
    have hp := isRamified_directChain n hprefix hφ
    have hUp := (hL n n.lt_succ_self).upOperator_directDatum (hG n n.le_succ) (hG (n + 1) le_rfl) hp
    simp only [directChain_succ, LinearMap.comp_apply, hUp,
      ih hprefix (fun j hj ↦ hG j (hj.trans n.le_succ)), map_smul, smul_smul, prod_range_succ_comm]

/-- *Glued double lifts as direct lifts after a power of $`\operatorname{Up}`.* Suppose the first
$`2 \cdot p` lifts obey the lift laws with factors $`\gamma_j`. Given a ramified vector {lean}`φ`
and an $`\operatorname{Up}`-family {lean}`g` at level $`0`, the composite of the first {lean}`p`
glued double lifts
$`d_i \cdot \pi(D) \sum_y L_{2i+1}(\mathrm{char}_y) \circ L_{2i}(\mathrm{lastCol}_y)` takes
{lean}`φ` to $`\prod_{i<p} (d_i \cdot \#\mathrm{prim}_i \cdot \prod_{j<2i+2} \gamma_j)` times the
first $`2p` direct lifts of $`\operatorname{Up}^p \varphi`, where $`\#\mathrm{prim}_i` is the number
of vectors of $`m_{2i+1} \to P \to \mathbb{F}` nonzero at every place. -/
theorem gluedChain_eq_smul_directChain [IsLocalHom red] (hred : Function.Surjective red) (p : ℕ)
    (hL : ∀ j < 2 * p,
      LiftLaw red (π j) (π (j + 1)) (D j) (D (j + 1)) (l j) (l (j + 1)) (L j) (γ j))
    {g : (m 0 → P → 𝔽) → GL (m 0) A} (hg : IsUpFamily red (l 0) g)
    (hφ : IsRamified red (π 0) φ) (ψ : (P → 𝔽) → k) (d : ℕ → k) :
    gluedChain π D L l ψ d p φ =
      (∏ i ∈ range p, (d i * #(piNonzeroVectors (m (2 * i + 1)) P 𝔽) *
        ∏ j ∈ range (2 * i + 2), γ j)) •
        directChain L l (2 * p) ((upOperator (π 0) (D 0) (l 0) g ψ ^ p) φ) := by
  classical
  -- `Up`-families at every level, equal to `g` at level `0`
  choose G hG using fun j ↦ exists_isUpFamily red hred (l j)
  set G' : ∀ j, (m j → P → 𝔽) → GL (m j) A := Function.update G 0 g
  have hG' (j : ℕ) : IsUpFamily red (l j) (G' j) := by
    rcases j with _ | j
    · simpa [G'] using hg
    · simpa [G'] using hG (j + 1)
  have hG'0 : G' 0 = g := by simp [G']
  induction p with
  | zero => simp
  | succ p ih =>
    have hprefix (j : ℕ) (hj : j < 2 * p) := hL j (by omega)
    have hp := hφ.upOperator_pow (D 0) (l 0) g ψ p
    have h := (hL (2 * p) (by omega)).gluedLift_apply_eq_smul hred (hL (2 * p + 1) (by omega))
      (hG' (2 * p)) (isRamified_directChain (2 * p) hprefix hp) ψ
    rw [upOperator_directChain (2 * p) hprefix (fun j _ ↦ hG' j) hp, hG'0] at h
    rw [gluedChain_succ, LinearMap.smul_apply, LinearMap.comp_apply, ih hprefix, map_smul, h,
      pow_succ', mul_apply_eq_comp]
    simp only [map_smul, smul_smul, prod_range_succ]
    congr 1
    ring

end ChainPlaces

end TauCeti.ThetaLift
