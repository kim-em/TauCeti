/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.SpecialUnitary
public import TauCeti.RepresentationTheory.ClassicalGroups.SymmetricPower.Basic
public import TauCeti.RepresentationTheory.SU2.Basic
import TauCeti.Algebra.GroupWithZero.Units.Basic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The symmetric powers of the standard representation of $`\operatorname{SU}(2)`

The candidate irreducible representations of $`\operatorname{SU}(2)` are the symmetric powers
$`\operatorname{Sym}^d(\mathbb{C}^2)` of the standard representation, of dimension $`d + 1`. This
file builds them, as the restriction of the symmetric powers of the standard representation of
$`\operatorname{GL}_2(\mathbb{C})` along the inclusion of $`\operatorname{SU}(2)`, and computes
their characters on the maximal torus.

The character computation is the *weight string*: on $`\operatorname{diag}(z, z^{-1})` the character
of $`\operatorname{Sym}^d` is

$`z^d + z^{d-2} + \cdots + z^{-d}`,

each of the $`d + 1` weights $`d, d-2, \ldots, -d` occurring exactly once. This is what the
highest-weight classification of the irreducible representations of $`\operatorname{SU}(2)` runs on,
and the value at the identity is the dimension $`d + 1`, the number of those weights.

The route is {name}`TauCeti.char_symPowerRep_diagonal`, which gives the character at a diagonal
matrix as the complete homogeneous symmetric polynomial $`h_d` in the diagonal entries, together
with its rank-two evaluation {name}`TauCeti.eval_hsymm_fin_two`: the geometric-looking sum
$`\sum_i x^i y^{d-i}`.

## Main definitions

* {forward}`TauCeti.SU2.toGL`: $`\operatorname{SU}(2)` as a subgroup of
  $`\operatorname{GL}_2(\mathbb{C})`.
* {forward}`TauCeti.SU2.symPower`: the $`d`-th symmetric power of the standard representation of
  $`\operatorname{SU}(2)`.

## Main results

* {forward}`TauCeti.SU2.toGL_comp_toSL`: the inclusion in $`\operatorname{GL}_2(\mathbb{C})` factors
  through $`\operatorname{SL}_2(\mathbb{C})`.
* {forward}`TauCeti.SU2.character_symPower_torusHom` and
  {forward}`TauCeti.SU2.character_symPower_torusHom_zpow`: the character of $`\operatorname{Sym}^d`
  on the maximal torus is the weight string $`\sum_{i \le d} z^{2i - d}`.
* {forward}`TauCeti.SU2.character_symPower_torusExp`: the same in exponential coordinates,
  $`\sum_{i \le d} e^{i(2i - d)\theta}`.
* {forward}`TauCeti.SU2.finrank_symPower` and {forward}`TauCeti.SU2.character_symPower_one`: the
  dimension, and so the character at the identity, is $`d + 1`.

## References

* Daniel Bump, _Lie Groups_, second edition, Chapter 3.
-/

public section

open Finset Matrix
open scoped TensorProduct

namespace TauCeti

/-! ### The symmetric powers of the standard representation -/

namespace SU2

/-- $`\operatorname{SU}(2)` as a subgroup of $`\operatorname{GL}_2(\mathbb{C})`: an element of the
group $`\operatorname{SU}(2)` is a unit there, and a unit of a submonoid of the matrices is a unit
of the matrices. -/
def toGL : SU2 →* GL (Fin 2) ℂ :=
  (Units.map (Submonoid.subtype _)).comp toUnits.toMonoidHom

@[simp]
theorem coe_toGL (g : SU2) :
    (toGL g : Matrix (Fin 2) (Fin 2) ℂ) = (g : Matrix (Fin 2) (Fin 2) ℂ) := (rfl)

/-- The inclusion of $`\operatorname{SU}(2)` into $`\operatorname{GL}_2(\mathbb{C})` is injective:
it does not move the underlying matrix. -/
theorem toGL_injective : Function.Injective (toGL : SU2 → GL (Fin 2) ℂ) := fun g h hgh =>
  Subtype.ext (by rw [← coe_toGL, ← coe_toGL, hgh])

/-- The inclusion of $`\operatorname{SU}(2)` in $`\operatorname{GL}_2(\mathbb{C})` factors through
$`\operatorname{SL}_2(\mathbb{C})`. -/
@[simp]
theorem toGL_comp_toSL :
    (SpecialLinearGroup.toGL (n := Fin 2) (R := ℂ)).comp
      Matrix.specialUnitaryGroup.toSL = toGL := by
  ext g i j
  simp only [MonoidHom.comp_apply, SpecialLinearGroup.coe_GL_coe_matrix,
    Matrix.specialUnitaryGroup.coe_toSL, coe_toGL]

/-- *The maximal torus of $`\operatorname{SU}(2)` inside the diagonal torus of
$`\operatorname{GL}_2(\mathbb{C})`*: {lean}`torusHom z` is the diagonal matrix
$`\operatorname{diag}(z, z^{-1})`. -/
theorem toGL_torusHom (z : Circle) :
    toGL (torusHom z) = GeneralLinearGroup.diagonal ![Circle.toUnits z, (Circle.toUnits z)⁻¹] := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  rw [coe_toGL, coe_torusHom, GeneralLinearGroup.coe_diagonal_apply]
  fin_cases i <;> fin_cases j <;>
    simp [torusMatrix_apply_zero_zero, torusMatrix_apply_zero_one, torusMatrix_apply_one_zero,
      torusMatrix_apply_one_one, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne,
      Units.val_inv_eq_inv_val]

variable (d : ℕ)

/-- *The {lean}`d`-th symmetric power of the standard representation of $`\operatorname{SU}(2)`*,
the candidate irreducible of dimension $`d + 1`: the restriction along {name}`TauCeti.SU2.toGL` of
the symmetric power of the standard representation of $`\operatorname{GL}_2(\mathbb{C})`. -/
noncomputable def symPower : Representation ℂ SU2 (Sym[ℂ]^d (Fin 2 → ℂ)) :=
  (symPowerRep ℂ 2 d).comp toGL

@[simp]
theorem symPower_apply (g : SU2) : symPower d g = symPowerRep ℂ 2 d (toGL g) := (rfl)

/-- *The action on a pure symmetric tensor is factor by factor*: {lean}`g` multiplies each factor of
$`v_1 \odot \cdots \odot v_d` by its own matrix. -/
theorem symPower_apply_tprod (g : SU2) (v : Fin d → (Fin 2 → ℂ)) :
    symPower d g (⨂ₛ[ℂ] i, v i) = ⨂ₛ[ℂ] i, (g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v i := by
  simp only [symPower_apply, symPowerRep, Representation.symmetricPower_apply_tprod,
    stdRep_apply_apply, coe_toGL]

/-- *The space $`\operatorname{Sym}^d(\mathbb{C}^2)` carrying {lean}`TauCeti.SU2.symPower d` has
dimension $`d + 1`*: a symmetric power of a free module is free on the unordered tuples of basis
indices, of which there are {lean}`Nat.multichoose 2 d = d + 1` in two variables. -/
@[simp]
theorem finrank_symPower : Module.finrank ℂ (Sym[ℂ]^d (Fin 2 → ℂ)) = d + 1 := by
  rw [SymmetricPower.finrank_eq, Module.finrank_fin_fun, Nat.multichoose_two]

/-- *The weight string.* On the maximal torus the character of $`\operatorname{Sym}^d(\mathbb{C}^2)`
is $`z^{-d} + z^{2-d} + \cdots + z^d`: the $`d + 1` weights $`-d, 2-d, \ldots, d` each occur once.
-/
theorem character_symPower_torusHom (z : Circle) :
    (symPower d).character (torusHom z)
      = ∑ i ∈ range (d + 1), (z : ℂ) ^ i * ((z : ℂ)⁻¹) ^ (d - i) := by
  rw [Representation.character, symPower_apply, toGL_torusHom, ← Representation.character,
    char_symPowerRep_diagonal, eval_hsymm_fin_two]
  refine sum_congr rfl fun i _ => ?_
  simp

/-- The weight string with the weights displayed as integer exponents $`2i - d`. -/
theorem character_symPower_torusHom_zpow (z : Circle) :
    (symPower d).character (torusHom z)
      = ∑ i ∈ range (d + 1), (z : ℂ) ^ (2 * (i : ℤ) - d) := by
  rw [character_symPower_torusHom]
  -- the diagonal entries `z` and `z⁻¹` contribute `i` and `d - i` factors to the `i`-th monomial
  exact sum_congr rfl fun i hi =>
    pow_mul_inv_pow_eq_zpow₀ (Circle.coe_ne_zero z) (Nat.lt_succ_iff.mp (mem_range.mp hi))

/-- *The weight string in exponential coordinates.* Writing the torus element as
$`\operatorname{diag}(e^{i\theta}, e^{-i\theta})`, the character of
$`\operatorname{Sym}^d(\mathbb{C}^2)` is $`\sum_i e^{i(2i-d)\theta}`: the classical
$`e^{id\theta} + e^{i(d-2)\theta} + \cdots + e^{-id\theta}`. -/
theorem character_symPower_torusExp (θ : ℝ) :
    (symPower d).character (torusExp θ)
      = ∑ i ∈ range (d + 1), Complex.exp ((2 * (i : ℂ) - d) * (θ * Complex.I)) := by
  rw [torusExp_def, character_symPower_torusHom_zpow]
  refine sum_congr rfl fun i _ => ?_
  rw [Circle.coe_exp, ← Complex.exp_intCast_mul]
  push_cast
  ring_nf

/-- *The dimension is $`d + 1`*: the character at the identity is the rank of the underlying
space, which is the number $`d + 1` of weights of the string above, each of multiplicity one. -/
theorem character_symPower_one : (symPower d).character 1 = (d : ℂ) + 1 := by
  rw [Representation.char_one, finrank_symPower]
  push_cast
  ring

end SU2

end TauCeti
