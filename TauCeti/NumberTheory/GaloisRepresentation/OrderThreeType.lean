/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import TauCeti.Algebra.Ring.GeomSum
public import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic
public import TauCeti.RepresentationTheory.Dihedral
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import scripts.DocRoles

set_option doc.verso true

/-!
# The two lattices of the order-three type at $`2`

Let $`\mathbb{Q}_4` be the unramified quadratic extension of $`\mathbb{Q}_2` and $`\chi'` a
character of $`G_{\mathbb{Q}_4}` of order three and niveau two, normalised by
$`\chi'(\operatorname{Art}(2)) = 1`, with values in $`\mathcal{O} = \mathbb{Z}_3[\zeta]`,
$`\zeta^2 + \zeta + 1 = 0`. The induced representation $`\operatorname{Ind} \chi'` of
$`G_{\mathbb{Q}_2}` is the *order-three type at $`2`* of Dieulefait and Pacetti (Lemma 2.3). It
factors through the Galois group of a dihedral extension of order six, in which a tame inertia
generator $`\sigma` maps to an element of order three and the Frobenius lift
$`\operatorname{Frob}_2` to an involution with
$`\operatorname{Frob}_2 \sigma \operatorname{Frob}_2^{-1} = \sigma^2`. So it is a representation of
{lean}`DihedralGroup 3`, with $`\sigma \mapsto r 1` and
$`\operatorname{Frob}_2 \mapsto \operatorname{sr}(0)`.

Its two stable lattices used by Dieulefait and Pacetti are written down here over an arbitrary
commutative ring $`R` containing an element $`\zeta` with $`\zeta^2 + \zeta + 1 = 0`; the standard
lattice only needs $`\zeta^3 = 1`:

* the _standard lattice_ $`L_0`, on which $`\sigma \mapsto \operatorname{diag}(\zeta, \zeta^2)` and
  $`\operatorname{Frob}_2 \mapsto (0, 1; 1, 0)` ({forward}`TauCeti.OrderThreeType.standardRep`), the
  dihedral type {name}`AddChar.dihedralRep` of the character $`i \mapsto \zeta^i` of {lean}`ZMod 3`;
* the _adapted lattice_ $`L_1 = \mathcal{O}(e_1 + e_2) \oplus \mathcal{O}\pi e_2`,
  $`\pi = \zeta - 1`, on which $`\sigma \mapsto (\zeta, 0; \zeta, \zeta^2)` and
  $`\operatorname{Frob}_2 \mapsto (1, \pi; 0, -1)` ({forward}`TauCeti.OrderThreeType.adaptedRep`).

The matrix $`P = (1, 0; 1, \pi)` of the inclusion $`L_1 \subseteq L_0` intertwines them, and when
$`\pi` is invertible (over the fraction field) it conjugates one into the other, so $`L_1` is a
second lattice in the same representation. Both constructions commute with every ring homomorphism.

Under a ring homomorphism sending $`\zeta` to $`1`, which forces $`3 = 0`, the two reductions
differ: inertia acts trivially on $`L_0/\pi L_0`, while on $`L_1/\pi L_1` it acts by the nontrivial
unipotent $`(1, 0; 1, 1)` and $`\operatorname{Frob}_2` acts by $`\operatorname{diag}(1, -1)`; over a
field the inertia invariants have dimension two and one. Conversely, over a field of characteristic
three, let $`S` be a unipotent matrix and $`F` an invertible matrix with $`F S F^{-1} = S^2`, the
images of $`\sigma` and $`\operatorname{Frob}_2` under a residual representation of the tame
quotient at $`2`. If $`S = 1` and $`F` has eigenvalues $`\pm\gamma`, then $`F` is conjugate to
$`\gamma` times the reduced Frobenius of $`L_0` (this step only needs $`2 \ne 0`). If $`S \ne 1`,
then $`(S, F)` is simultaneously conjugate to the reduction of $`L_1` with $`\operatorname{Frob}_2`
multiplied by a unit scalar. This is the choice of lattice in the proof of Lemma 2.3.

## Main definitions

* {forward}`TauCeti.OrderThreeType.standardRep`: the action on the standard lattice $`L_0`.
* {forward}`TauCeti.OrderThreeType.adaptedRep`: the action on the adapted lattice $`L_1`.
* {forward}`TauCeti.OrderThreeType.latticeInclusion`: the matrix $`(1, 0; 1, \zeta - 1)` of
  $`L_1 \subseteq L_0`.

## Main statements

* {forward}`TauCeti.OrderThreeType.standardRep_mul_latticeInclusion`: the inclusion is equivariant.
* {forward}`TauCeti.OrderThreeType.adaptedRep_eq_inv_mul_mul`: when $`\zeta - 1` is a unit the two
  representations are conjugate.
* {forward}`TauCeti.OrderThreeType.map_comp_standardRep`,
  {forward}`TauCeti.OrderThreeType.map_comp_adaptedRep`: compatibility with change of coefficients,
  in particular with reduction modulo $`\pi`; the pointwise forms are
  {forward}`TauCeti.OrderThreeType.map_standardRep` and
  {forward}`TauCeti.OrderThreeType.map_adaptedRep`.
* {forward}`TauCeti.OrderThreeType.trace_standardRep_sr`,
  {forward}`TauCeti.OrderThreeType.trace_adaptedRep_sr`: every Frobenius lift has trace zero on both
  lattices.
* {forward}`TauCeti.OrderThreeType.finrank_ker_standardRep_r_one_sub_one`,
  {forward}`TauCeti.OrderThreeType.finrank_ker_adaptedRep_r_one_sub_one`: the reduced inertia
  invariants have dimension two on $`L_0` and one on $`L_1`.
* {forward}`TauCeti.OrderThreeType.exists_conj_standardRep`,
  {forward}`TauCeti.OrderThreeType.exists_conj_adaptedRep`: the selection of the lattice whose
  reduction realises a given residual representation.

## References

* L. V. Dieulefait and A. M. Pacetti, _A simplified proof of Serre's conjectures_,
  arXiv:2108.07577v2, Lemma 2.3 and its proof.
-/

public section

open Matrix DihedralGroup

namespace TauCeti.OrderThreeType

section Lattices

variable {R : Type*} [CommRing R] {ζ : R}

/-- The inertia matrix $`(\zeta, 0; \zeta, \zeta^2)` of the adapted lattice, with inverse
$`(\zeta^2, 0; -\zeta, \zeta)`. -/
private def adaptedInertia (hζ : ζ ^ 2 + ζ + 1 = 0) : GL (Fin 2) R where
  val := !![ζ, 0; ζ, ζ ^ 2]
  inv := !![ζ ^ 2, 0; -ζ, ζ]
  val_inv := by
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> grind
  inv_val := by
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> grind

/-- The Frobenius matrix $`(1, \zeta - 1; 0, -1)` of the adapted lattice, an involution. -/
private def adaptedFrob (ζ : R) : GL (Fin 2) R where
  val := !![1, ζ - 1; 0, -1]
  inv := !![1, ζ - 1; 0, -1]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma adaptedFrob_mul_self : adaptedFrob ζ * adaptedFrob ζ = 1 :=
  Units.ext <| by ext i j; fin_cases i <;> fin_cases j <;> simp [adaptedFrob]

private lemma adaptedInertia_pow_three (hζ : ζ ^ 2 + ζ + 1 = 0) : adaptedInertia hζ ^ 3 = 1 :=
  Units.ext <| by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [adaptedInertia, pow_succ] <;>
      grind

private lemma adaptedFrob_mul_adaptedInertia_mul_adaptedFrob (hζ : ζ ^ 2 + ζ + 1 = 0) :
    adaptedFrob ζ * adaptedInertia hζ * adaptedFrob ζ = adaptedInertia hζ ^ 2 :=
  Units.ext <| by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [adaptedFrob, adaptedInertia, pow_succ] <;>
      grind

/-- The *standard lattice* $`L_0 = \mathcal{O}e_1 \oplus \mathcal{O}e_2` of the order-three type at
$`2`, as a representation of {lean}`DihedralGroup 3`: the rotation {lean}`(r 1 : DihedralGroup 3)`
(a tame inertia generator) acts by $`\operatorname{diag}(\zeta, \zeta^2)` and the reflection
$`\operatorname{sr}(0)` (a Frobenius lift) by $`(0, 1; 1, 0)`. It is the representation
{name}`AddChar.dihedralRep` induced from the character $`i \mapsto \zeta^i` of the rotations. -/
def standardRep (hζ : ζ ^ 3 = 1) : DihedralGroup 3 →* GL (Fin 2) R :=
  (AddChar.zmodChar 3 hζ).dihedralRep

/-- The *adapted lattice* $`L_1 = \mathcal{O}(e_1 + e_2) \oplus \mathcal{O}\pi e_2`,
$`\pi = \zeta - 1`, of the order-three type at $`2`, as a representation of {lean}`DihedralGroup 3`
in the basis $`e_1 + e_2, \pi e_2`: the rotation {lean}`(r 1 : DihedralGroup 3)` acts by
$`(\zeta, 0; \zeta, \zeta^2)` and the reflection $`\operatorname{sr}(0)` by $`(1, \pi; 0, -1)`. -/
def adaptedRep (hζ : ζ ^ 2 + ζ + 1 = 0) : DihedralGroup 3 →* GL (Fin 2) R :=
  dihedralHom (s := adaptedFrob ζ) (t := adaptedFrob ζ * adaptedInertia hζ) adaptedFrob_mul_self
    (by
      rw [← mul_assoc, adaptedFrob_mul_adaptedInertia_mul_adaptedFrob, ← pow_succ,
        adaptedInertia_pow_three])
    (by rw [← mul_assoc, adaptedFrob_mul_self, one_mul, adaptedInertia_pow_three])

private lemma adaptedRep_r_one' (hζ : ζ ^ 2 + ζ + 1 = 0) :
    adaptedRep hζ (r 1) = adaptedInertia hζ := by
  rw [adaptedRep, dihedralHom_r, ← mul_assoc, adaptedFrob_mul_self, one_mul,
    ZMod.cast_eq_val, ZMod.val_one, Nat.cast_one, zpow_one]

private lemma adaptedRep_sr_zero' (hζ : ζ ^ 2 + ζ + 1 = 0) :
    adaptedRep hζ (sr 0) = adaptedFrob ζ := by
  rw [adaptedRep, dihedralHom_sr, ZMod.cast_zero, zpow_zero, mul_one]

/-- A tame inertia generator acts on the standard lattice by $`\operatorname{diag}(\zeta, \zeta^2)`.
-/
@[simp]
theorem standardRep_r_one (hζ : ζ ^ 3 = 1) :
    (standardRep hζ (r 1) : Matrix (Fin 2) (Fin 2) R) = !![ζ, 0; 0, ζ ^ 2] := by
  simp [standardRep, AddChar.zmodChar_apply, show (1 : ZMod 3).val = 1 by decide,
    show (-1 : ZMod 3).val = 2 by decide]

/-- A Frobenius lift acts on the standard lattice by $`(0, 1; 1, 0)`. -/
@[simp]
theorem standardRep_sr_zero (hζ : ζ ^ 3 = 1) :
    (standardRep hζ (sr 0) : Matrix (Fin 2) (Fin 2) R) = !![0, 1; 1, 0] := by
  simp [standardRep]

/-- A tame inertia generator acts on the adapted lattice by $`(\zeta, 0; \zeta, \zeta^2)`. -/
@[simp]
theorem adaptedRep_r_one (hζ : ζ ^ 2 + ζ + 1 = 0) :
    (adaptedRep hζ (r 1) : Matrix (Fin 2) (Fin 2) R) = !![ζ, 0; ζ, ζ ^ 2] := by
  simp [adaptedRep_r_one', adaptedInertia]

/-- A Frobenius lift acts on the adapted lattice by $`(1, \zeta - 1; 0, -1)`. -/
@[simp]
theorem adaptedRep_sr_zero (hζ : ζ ^ 2 + ζ + 1 = 0) :
    (adaptedRep hζ (sr 0) : Matrix (Fin 2) (Fin 2) R) = !![1, ζ - 1; 0, -1] := by
  simp [adaptedRep_sr_zero', adaptedFrob]

/-- Every Frobenius lift {lean}`sr i` is conjugate to $`\operatorname{sr}(0)` by the rotation
{lean}`r i`: in {lean}`DihedralGroup 3`, {lean}`r i * sr 0 * (r i)⁻¹ = sr (-2 * i)` and
{lean}`sr (-2 * i) = sr i`. -/
private lemma r_mul_sr_zero_mul_inv (i : ZMod 3) : r i * sr 0 * (r i)⁻¹ = sr i := by
  rw [dihedralR_mul_sr_mul_inv]
  congr 1
  revert i
  decide

/-- The matrix $`(1, 0; 1, \zeta - 1)` of the inclusion of the adapted lattice $`L_1` into the
standard lattice $`L_0`: its columns are the coordinates of $`e_1 + e_2` and $`\pi e_2` in the basis
$`e_1, e_2`.
-/
def latticeInclusion (ζ : R) : Matrix (Fin 2) (Fin 2) R :=
  !![1, 0; 1, ζ - 1]

/-- The entries of {lean}`latticeInclusion ζ`. -/
theorem latticeInclusion_def (ζ : R) : latticeInclusion ζ = !![1, 0; 1, ζ - 1] := by
  rw [latticeInclusion]

/-- The index of $`L_1` in $`L_0` is generated by $`\pi = \zeta - 1`. -/
@[simp]
theorem det_latticeInclusion (ζ : R) : (latticeInclusion ζ).det = ζ - 1 := by
  simp [latticeInclusion, det_fin_two_of]

private lemma semiconjBy_latticeInclusion (hζ : ζ ^ 2 + ζ + 1 = 0) (g : DihedralGroup 3) :
    SemiconjBy (latticeInclusion ζ) (adaptedRep hζ g : Matrix (Fin 2) (Fin 2) R)
      (standardRep (pow_three_eq_one_of_sq_add_add_one_eq_zero hζ) g) := by
  have hD : SemiconjBy (latticeInclusion ζ) (adaptedInertia hζ : Matrix (Fin 2) (Fin 2) R)
      (standardRep (pow_three_eq_one_of_sq_add_add_one_eq_zero hζ) (r 1)) := by
    unfold SemiconjBy
    rw [standardRep_r_one]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [latticeInclusion, adaptedInertia] <;> grind
  have hF : SemiconjBy (latticeInclusion ζ) (adaptedFrob ζ : Matrix (Fin 2) (Fin 2) R)
      (standardRep (pow_three_eq_one_of_sq_add_add_one_eq_zero hζ) (sr 0)) := by
    unfold SemiconjBy
    rw [standardRep_sr_zero]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [latticeInclusion, adaptedFrob]
  rcases g with i | i
  · rw [map_dihedralR_eq_zpow (standardRep _), map_dihedralR_eq_zpow (adaptedRep hζ),
      adaptedRep_r_one']
    exact hD.units_zpow_right _
  · rw [map_dihedralSr_eq_mul_zpow (standardRep _), map_dihedralSr_eq_mul_zpow (adaptedRep hζ),
      adaptedRep_r_one', adaptedRep_sr_zero', Units.val_mul, Units.val_mul]
    exact hF.mul_right (hD.units_zpow_right _)

/-- *The inclusion $`L_1 \subseteq L_0` is equivariant*: {lean}`latticeInclusion ζ` intertwines the
adapted and the standard lattice. -/
theorem standardRep_mul_latticeInclusion (hζ : ζ ^ 2 + ζ + 1 = 0) (g : DihedralGroup 3) :
    (standardRep (pow_three_eq_one_of_sq_add_add_one_eq_zero hζ) g : Matrix (Fin 2) (Fin 2) R) *
        latticeInclusion ζ =
      latticeInclusion ζ * adaptedRep hζ g :=
  (semiconjBy_latticeInclusion hζ g).eq.symm

/-- *$`L_1` is a lattice in the same representation.* When $`\pi = \zeta - 1` is invertible, as over
the fraction field of $`\mathbb{Z}_3[\zeta]`, the adapted representation is the standard one
conjugated by {lean}`latticeInclusion ζ`. -/
theorem adaptedRep_eq_inv_mul_mul (hζ : ζ ^ 2 + ζ + 1 = 0) (hπ : IsUnit (ζ - 1))
    (g : DihedralGroup 3) :
    (adaptedRep hζ g : Matrix (Fin 2) (Fin 2) R) =
      (latticeInclusion ζ)⁻¹ * standardRep (pow_three_eq_one_of_sq_add_add_one_eq_zero hζ) g *
        latticeInclusion ζ := by
  have h : IsUnit (latticeInclusion ζ).det := by rwa [det_latticeInclusion]
  rw [mul_assoc, standardRep_mul_latticeInclusion, ← mul_assoc, nonsing_inv_mul _ h, one_mul]

/-- Every Frobenius lift acts on the standard lattice with trace zero. -/
@[simp]
theorem trace_standardRep_sr (hζ : ζ ^ 3 = 1) (i : ZMod 3) :
    (standardRep hζ (sr i) : Matrix (Fin 2) (Fin 2) R).trace = 0 :=
  AddChar.trace_dihedralRep_sr _ i

/-- Every Frobenius lift acts on the adapted lattice with trace zero. -/
@[simp]
theorem trace_adaptedRep_sr (hζ : ζ ^ 2 + ζ + 1 = 0) (i : ZMod 3) :
    (adaptedRep hζ (sr i) : Matrix (Fin 2) (Fin 2) R).trace = 0 := by
  rw [← r_mul_sr_zero_mul_inv, map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul,
    trace_units_conj]
  simp [trace_fin_two_of]

end Lattices

section BaseChange

variable {R S : Type*} [CommRing R] [CommRing S] {ζ : R} {ξ : S}

private lemma map_adaptedInertia (f : R →+* S) (hf : f ζ = ξ) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (hξ : ξ ^ 2 + ξ + 1 = 0) :
    Matrix.GeneralLinearGroup.map f (adaptedInertia hζ) = adaptedInertia hξ := by
  subst hf
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adaptedInertia]

private lemma map_adaptedFrob (f : R →+* S) (hf : f ζ = ξ) :
    Matrix.GeneralLinearGroup.map f (adaptedFrob ζ) = adaptedFrob ξ := by
  subst hf
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adaptedFrob]

/-- The standard lattice commutes with change of coefficients along any ring homomorphism {lean}`f`;
for {lean}`f ζ = 1` this is its reduction modulo $`\pi`. -/
theorem map_comp_standardRep (f : R →+* S) (hf : f ζ = ξ) (hζ : ζ ^ 3 = 1) (hξ : ξ ^ 3 = 1) :
    (Matrix.GeneralLinearGroup.map f).comp (standardRep hζ) = standardRep hξ := by
  have hψ : f.toMonoidHom.compAddChar (AddChar.zmodChar 3 hζ) = AddChar.zmodChar 3 hξ := by
    ext a
    simp [AddChar.zmodChar_apply, hf]
  refine MonoidHom.ext fun g => ?_
  rw [MonoidHom.comp_apply, standardRep, AddChar.map_dihedralRep, hψ, standardRep]

/-- The adapted lattice commutes with change of coefficients along any ring homomorphism {lean}`f`;
for {lean}`f ζ = 1` this is its reduction modulo $`\pi`. -/
theorem map_comp_adaptedRep (f : R →+* S) (hf : f ζ = ξ) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (hξ : ξ ^ 2 + ξ + 1 = 0) :
    (Matrix.GeneralLinearGroup.map f).comp (adaptedRep hζ) = adaptedRep hξ := by
  rw [adaptedRep, adaptedRep]
  exact MonoidHom.comp_dihedralHom _ _ _ _ _ _ _ (map_adaptedFrob f hf)
    (by rw [map_mul, map_adaptedFrob f hf, map_adaptedInertia f hf hζ hξ])

/-- The standard lattice commutes with change of coefficients, evaluated at a group element. -/
@[simp]
theorem map_standardRep (f : R →+* S) (hζ : ζ ^ 3 = 1) (g : DihedralGroup 3) :
    Matrix.GeneralLinearGroup.map f (standardRep hζ g) =
      standardRep (ζ := f ζ) (by rw [← map_pow, hζ, map_one]) g :=
  DFunLike.congr_fun (map_comp_standardRep f rfl hζ _) g

/-- The adapted lattice commutes with change of coefficients, evaluated at a group element. -/
@[simp]
theorem map_adaptedRep (f : R →+* S) (hζ : ζ ^ 2 + ζ + 1 = 0) (g : DihedralGroup 3) :
    Matrix.GeneralLinearGroup.map f (adaptedRep hζ g) =
      adaptedRep (ζ := f ζ) (by rw [← map_pow, ← map_add, ← map_one f, ← map_add, hζ, map_zero])
        g :=
  DFunLike.congr_fun (map_comp_adaptedRep f rfl hζ _) g

end BaseChange

/-! ### The reductions modulo $`\pi`

Where $`\zeta` becomes $`1`, which for the adapted lattice forces $`3 = 0`, the two lattices are the
representations at $`\zeta = 1` ({forward}`TauCeti.OrderThreeType.map_comp_standardRep`,
{forward}`TauCeti.OrderThreeType.map_comp_adaptedRep`). Inertia acts trivially on the reduction of
$`L_0` and by the nontrivial unipotent $`(1, 0; 1, 1)` on that of $`L_1`. -/

section Reduction

variable {R : Type*} [CommRing R]

/-- *Inertia acts trivially on $`L_0/\pi L_0`.* -/
@[simp]
theorem standardRep_r_eq_one (i : ZMod 3) :
    standardRep (one_pow 3 : (1 : R) ^ 3 = 1) (r i) = 1 :=
  Units.ext <| by simp [standardRep, AddChar.zmodChar_apply, one_fin_two]

variable {k : Type*} [Field k]

/-- Over a field in which $`\zeta = 1`, the inertia invariants of the reduction of the standard
lattice are two-dimensional. -/
theorem finrank_ker_standardRep_r_one_sub_one :
    Module.finrank k (LinearMap.ker
      (toLin' ((standardRep (one_pow 3 : (1 : k) ^ 3 = 1) (r 1) : Matrix (Fin 2) (Fin 2) k) - 1)))
      = 2 := by
  rw [standardRep_r_eq_one, Units.val_one, sub_self, map_zero, LinearMap.ker_zero]
  simp

/-- Over a field in which $`\zeta = 1`, the inertia invariants of the reduction of the adapted
lattice are one-dimensional, spanned by the second basis vector $`\pi e_2`. -/
theorem finrank_ker_adaptedRep_r_one_sub_one (h : (1 : k) ^ 2 + 1 + 1 = 0) :
    Module.finrank k
      (LinearMap.ker (toLin' ((adaptedRep h (r 1) : Matrix (Fin 2) (Fin 2) k) - 1))) = 1 := by
  have hker : LinearMap.ker (toLin' ((adaptedRep h (r 1) : Matrix (Fin 2) (Fin 2) k) - 1)) =
      k ∙ Pi.single 1 1 := by
    ext v
    simp only [LinearMap.mem_ker, adaptedRep_r_one, Submodule.mem_span_singleton]
    constructor
    · intro hv
      have h0 : v 0 = 0 := by simpa [mulVec, dotProduct, Fin.sum_univ_two] using congrFun hv 1
      refine ⟨v 1, ?_⟩
      ext j
      fin_cases j <;> simp [h0]
    · rintro ⟨a, rfl⟩
      ext j
      fin_cases j <;> simp
  rw [hker, finrank_span_singleton (by simp)]

/-- *Selecting $`L_0`.* Over a field of characteristic other than two (such as a residue field of
characteristic three, where $`\zeta = 1`), a Frobenius {lean}`F` with eigenvalues {lean}`γ` and
$`-\gamma` (trace $`0`, determinant $`-\gamma^2`) is conjugate to the reduction of the standard
lattice's Frobenius twisted by {lean}`γ`. Together with the trivial inertia action on $`L_0/\pi L_0`
({name}`TauCeti.OrderThreeType.standardRep_r_eq_one`), the reduction of $`L_0` twisted by the
unramified character $`\operatorname{Frob}_2 \mapsto \gamma` realises every residual representation
of the tame quotient at $`2` on which inertia acts trivially and $`\operatorname{Frob}_2` has
eigenvalues $`\pm\gamma`. -/
theorem exists_conj_standardRep (h2 : (2 : k) ≠ 0) (F : GL (Fin 2) k) (γ : kˣ)
    (htr : (F : Matrix (Fin 2) (Fin 2) k).trace = 0)
    (hdet : (F : Matrix (Fin 2) (Fin 2) k).det = -(γ : k) ^ 2) :
    ∃ B : GL (Fin 2) k,
      B * F * B⁻¹ = Matrix.GeneralLinearGroup.scalar (Fin 2) γ *
        standardRep (one_pow 3 : (1 : k) ^ 3 = 1) (sr 0) := by
  suffices ∃ Q : GL (Fin 2) k,
      F * Q = Q * (Matrix.GeneralLinearGroup.scalar (Fin 2) γ *
        standardRep (one_pow 3 : (1 : k) ^ 3 = 1) (sr 0)) by
    obtain ⟨Q, hQ⟩ := this
    exact ⟨Q⁻¹, by rw [inv_inv, mul_assoc, hQ, ← mul_assoc, inv_mul_cancel, one_mul]⟩
  have hγ : (γ : k) ≠ 0 := γ.ne_zero
  obtain ⟨a, b, c, d, hF⟩ : ∃ a b c d : k, (F : Matrix (Fin 2) (Fin 2) k) = !![a, b; c, d] :=
    ⟨_, _, _, _, eta_fin_two _⟩
  rw [hF, trace_fin_two_of] at htr
  rw [hF, det_fin_two_of] at hdet
  -- The columns `v` and `F v / γ` form the required basis whenever `v` is not an eigenvector.
  have key (x y : k) (hxy : x * (c * x + d * y) - y * (a * x + b * y) ≠ 0) :
      ∃ Q : GL (Fin 2) k,
        F * Q = Q * (Matrix.GeneralLinearGroup.scalar (Fin 2) γ *
          standardRep (one_pow 3 : (1 : k) ^ 3 = 1) (sr 0)) := by
    refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero
      !![x, (a * x + b * y) / γ; y, (c * x + d * y) / γ] ?_, ?_⟩
    · rw [det_fin_two_of]
      contrapose hxy
      field_simp at hxy
      linear_combination hxy
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [hF, ← smul_eq_diagonal_mul] <;> field_simp <;>
        grind
  by_cases hc : c = 0
  · by_cases hb : b = 0
    · subst hb hc
      refine key 1 1 ?_
      have ha : a ≠ 0 := by
        rintro rfl
        exact hγ (pow_eq_zero_iff two_ne_zero |>.mp (by linear_combination hdet))
      have hd : d = -a := by linear_combination htr
      subst hd
      intro h'
      exact mul_ne_zero h2 ha (by linear_combination -h')
    · exact key 0 1 (by simpa using hb)
  · exact key 1 0 (by simpa using hc)

/-- A nontrivial square-zero perturbation {lean}`S` of the identity is conjugate to the inertia
matrix $`(1, 0; 1, 1)` of $`L_1/\pi L_1`. -/
private lemma exists_mul_eq_mul_adaptedRep_r_one (h : (1 : k) ^ 2 + 1 + 1 = 0)
    {S : GL (Fin 2) k} (hS : ((S : Matrix (Fin 2) (Fin 2) k) - 1) ^ 2 = 0) (hS1 : S ≠ 1) :
    ∃ Q : GL (Fin 2) k, S * Q = Q * adaptedRep h (r 1) := by
  obtain ⟨a, b, c, d, hSm⟩ : ∃ a b c d : k,
      (S : Matrix (Fin 2) (Fin 2) k) = !![1 + a, b; c, 1 + d] :=
    ⟨S 0 0 - 1, S 0 1, S 1 0, S 1 1 - 1, by rw [eta_fin_two (S : Matrix (Fin 2) (Fin 2) k)]; simp⟩
  have hn : (S : Matrix (Fin 2) (Fin 2) k) - 1 = !![a, b; c, d] := by
    rw [hSm]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [hn, sq, mul_fin_two] at hS
  have h00 : a * a + b * c = 0 := by simpa using congrFun (congrFun hS 0) 0
  have h10 : c * a + d * c = 0 := by simpa using congrFun (congrFun hS 1) 0
  have h11 : c * b + d * d = 0 := by simpa using congrFun (congrFun hS 1) 1
  by_cases hc : c = 0
  · subst hc
    have ha : a = 0 := mul_self_eq_zero.mp (by simpa using h00)
    have hd : d = 0 := mul_self_eq_zero.mp (by simpa using h11)
    subst ha hd
    have hb : b ≠ 0 := by
      rintro rfl
      exact hS1 (Units.ext (by rw [hSm]; simp [one_fin_two]))
    refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, b; 1, 0] (by simpa using hb), ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hSm]
  · refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, a; 0, c] (by simpa using hc), ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hSm] <;> grind

/-- A Frobenius {lean}`F` satisfying the tame relation $`F D F^{-1} = D^2` with the reduced inertia
$`D = (1, 0; 1, 1)` of $`L_1` is, after a conjugation commuting with $`D`, a scalar multiple of the
reduced Frobenius $`\operatorname{diag}(1, -1)`. -/
private lemma exists_commute_adaptedRep_r_one (h : (1 : k) ^ 2 + 1 + 1 = 0) {F : GL (Fin 2) k}
    (hF : F * adaptedRep h (r 1) = adaptedRep h (r 1) ^ 2 * F) :
    ∃ (u : kˣ) (Q : GL (Fin 2) k), adaptedRep h (r 1) * Q = Q * adaptedRep h (r 1) ∧
      F * Q = Q * (Matrix.GeneralLinearGroup.scalar (Fin 2) u * adaptedRep h (sr 0)) := by
  obtain ⟨p, q, x, t, hFm⟩ : ∃ p q x t : k, (F : Matrix (Fin 2) (Fin 2) k) = !![p, q; x, t] :=
    ⟨_, _, _, _, eta_fin_two _⟩
  have hF' := congrArg Units.val hF
  simp only [Units.val_mul, adaptedRep_r_one, hFm, sq] at hF'
  have hq : q = 0 := by simpa using congrFun (congrFun hF' 0) 0
  have ht : t = 2 * p := by
    have e : x + t = (1 + 1) * p + x := by simpa using congrFun (congrFun hF' 1) 0
    linear_combination e
  subst hq ht
  have hp : p ≠ 0 := by
    rintro rfl
    exact F.det_ne_zero (by simp [hFm])
  refine ⟨Units.mk0 p hp,
    Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 0; -x / p, 1] (by simp), ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [add_comm]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [hFm, ← smul_eq_diagonal_mul] <;> field_simp <;> grind

/-- *Selecting $`L_1`.* Over a field in which $`\zeta = 1`, let {lean}`S` be a nontrivial unipotent
($`(S - 1)^2 = 0`, $`S \ne 1`) and {lean}`F` an invertible matrix with $`F S F^{-1} = S^2`, the
image of a tame inertia generator and of $`\operatorname{Frob}_2` under a residual representation of
the tame quotient at $`2`. Then $`(S, F)` is simultaneously conjugate to the reduction of the
adapted lattice twisted by an unramified scalar $`u`: {lean}`S` to $`(1, 0; 1, 1)` and {lean}`F` to
$`u \cdot \operatorname{diag}(1, -1)`. The standard lattice cannot serve here, since inertia acts
trivially on its reduction ({name}`TauCeti.OrderThreeType.standardRep_r_eq_one`). -/
theorem exists_conj_adaptedRep (h : (1 : k) ^ 2 + 1 + 1 = 0) {S F : GL (Fin 2) k}
    (hS : ((S : Matrix (Fin 2) (Fin 2) k) - 1) ^ 2 = 0) (hS1 : S ≠ 1) (hFS : F * S = S ^ 2 * F) :
    ∃ (u : kˣ) (B : GL (Fin 2) k), B * S * B⁻¹ = adaptedRep h (r 1) ∧
      B * F * B⁻¹ = Matrix.GeneralLinearGroup.scalar (Fin 2) u * adaptedRep h (sr 0) := by
  obtain ⟨Q₁, hQ₁⟩ := exists_mul_eq_mul_adaptedRep_r_one h hS hS1
  set D := adaptedRep h (r 1)
  have hS' : S = Q₁ * D * Q₁⁻¹ := by rw [← hQ₁, mul_inv_cancel_right]
  have hF' : Q₁⁻¹ * F * Q₁ * D = D ^ 2 * (Q₁⁻¹ * F * Q₁) :=
    calc Q₁⁻¹ * F * Q₁ * D = Q₁⁻¹ * (F * S) * Q₁ := by rw [hS']; group
      _ = Q₁⁻¹ * (S ^ 2 * F) * Q₁ := by rw [hFS]
      _ = D ^ 2 * (Q₁⁻¹ * F * Q₁) := by rw [hS', conj_pow]; group
  obtain ⟨u, Q₂, hD, hQ₂⟩ := exists_commute_adaptedRep_r_one h hF'
  refine ⟨u, (Q₁ * Q₂)⁻¹, ?_, ?_⟩
  · rw [inv_inv, hS', _root_.mul_inv_rev]
    calc Q₂⁻¹ * Q₁⁻¹ * (Q₁ * D * Q₁⁻¹) * (Q₁ * Q₂) = Q₂⁻¹ * (D * Q₂) := by group
      _ = D := by rw [hD, inv_mul_cancel_left]
  · rw [inv_inv, _root_.mul_inv_rev]
    calc Q₂⁻¹ * Q₁⁻¹ * F * (Q₁ * Q₂) = Q₂⁻¹ * (Q₁⁻¹ * F * Q₁ * Q₂) := by group
      _ = _ := by rw [hQ₂, inv_mul_cancel_left]

end Reduction

end TauCeti.OrderThreeType
