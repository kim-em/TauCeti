/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Derivation.Matrix
public import TauCeti.RingTheory.Derivation.PCurvature.Basic
public import TauCeti.RingTheory.Derivation.PCurvature.RankOne
import scripts.DocRoles

set_option doc.verso true

/-!
# The $`p`-curvature of a connection on a free module

On the free module $`\iota \to A` with $`\iota` finite, a Kähler-valued connection is determined
along a derivation $`D` by its connection matrix $`\Gamma(D)`, whose $`j`-th column is
$`\nabla_D e_j` ({forward}`TauCeti.ModuleConnection.connectionMatrix`): the covariant derivative is
$`\nabla_D v = D v + \Gamma(D) v`
({forward}`TauCeti.ModuleConnection.evalDerivation_apply_eq_add_mulVec`). Its $`p`-curvature
$`\psi(D) = (\nabla_D)^p - \nabla_{D^{[p]}}` is $`A`-linear, and its matrix is
$`\Gamma_p(D) - \Gamma(D^p)`. Here $`\Gamma_k(D)` is the matrix whose $`j`-th column is
$`(\nabla_D)^k e_j`, computed by the recursion $`\Gamma_0 = 1`,
$`\Gamma_{k + 1} = D(\Gamma_k) + \Gamma(D) \Gamma_k` with $`D` applied entrywise
({name}`Derivation.iteratedConnectionMatrix`,
{forward}`TauCeti.ModuleConnection.pCurvature_eq_toLin'`). In general $`\Gamma_k(D)` is not the
matrix of $`(\nabla_D)^k`, which need not be $`A`-linear; the formula holds because $`\psi(D)` is
$`A`-linear, hence determined by its values on the $`e_j`. This is how the $`p`-curvature of an
explicit system of linear differential equations is computed.

In rank one, the connection on $`A` acts along $`D` as $`D + \omega(D)` with
$`\omega(D) = \nabla_D 1` ({forward}`TauCeti.ModuleConnection.evalDerivation_eq_add_mulLeft`), and
Jacobson's formula in rank one ({name}`Derivation.rankOne_pCurvature_eq`) turns the $`p`-curvature
into multiplication by $`\omega(D)^p + D^{[p - 1]}(\omega(D)) - \omega(D^{[p]})`
({forward}`TauCeti.ModuleConnection.pCurvature_eq_mulLeft`).

## Main statements

* {forward}`TauCeti.ModuleConnection.pCurvature_eq_toLin'`: the matrix formula
  $`\psi(D) = \Gamma_p(D) - \Gamma(D^p)`.
* {forward}`TauCeti.ModuleConnection.pCurvature_eq_zero_iff_iteratedConnectionMatrix_eq`:
  $`\psi(D) = 0` if and only if $`\Gamma_p(D) = \Gamma(D^p)`.
* {forward}`TauCeti.ModuleConnection.pCurvature_eq_mulLeft`: the $`p`-curvature of a connection on
  $`A` is multiplication by $`\omega(D)^p + D^{[p - 1]}(\omega(D)) - \omega(D^{[p]})`.

## References

* N. M. Katz, *Nilpotent connections and the monodromy theorem: applications of a result of
  Turrittin*, Publ. Math. IHÉS *39* (1970), 175--232, §5.
-/

public section

open scoped Matrix

namespace TauCeti.ModuleConnection

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

section Matrix

variable {ι : Type*} [DecidableEq ι] (c : ModuleConnection (KaehlerDifferential.D R A) (ι → A))

/-- The connection matrix $`\Gamma(D)` of a connection on the free module $`\iota \to A` along the
derivation {lean}`D`: its $`j`-th column is the covariant derivative $`\nabla_D e_j` of the $`j`-th
standard basis vector. -/
noncomputable def connectionMatrix (D : Derivation R A A) : Matrix ι ι A :=
  Matrix.of fun i j ↦ c.evalDerivation D (Pi.single j 1) i

@[simp]
theorem connectionMatrix_apply (D : Derivation R A A) (i j : ι) :
    c.connectionMatrix D i j = c.evalDerivation D (Pi.single j 1) i :=
  (rfl)

@[simp]
theorem connectionMatrix_add (D E : Derivation R A A) :
    c.connectionMatrix (D + E) = c.connectionMatrix D + c.connectionMatrix E := by
  ext i j
  simp

@[simp]
theorem connectionMatrix_smul (a : A) (D : Derivation R A A) :
    c.connectionMatrix (a • D) = a • c.connectionMatrix D := by
  ext i j
  simp

variable [Fintype ι]

/-- On the free module $`\iota \to A`, the covariant derivative along {lean}`D` is the entrywise
derivative plus the connection matrix: $`\nabla_D v = D v + \Gamma(D) v`. -/
theorem evalDerivation_apply_eq_add_mulVec (D : Derivation R A A) (v : ι → A) :
    c.evalDerivation D v = (fun i ↦ D (v i)) + c.connectionMatrix D *ᵥ v := by
  conv_lhs => rw [pi_eq_sum_univ' v]
  ext i
  simp [Matrix.mulVec, dotProduct, Pi.single_apply, Finset.sum_add_distrib, add_comm, mul_comm]

/-- The {lean}`k`-th power of the covariant derivative along {lean}`D` sends the {lean}`j`-th
standard basis vector to the {lean}`j`-th column of the matrix $`\Gamma_k(D)` defined by
$`\Gamma_0 = 1` and $`\Gamma_{k + 1} = D(\Gamma_k) + \Gamma(D) \Gamma_k`. -/
theorem evalDerivation_pow_apply_single_one (D : Derivation R A A) (k : ℕ) (j : ι) :
    (c.evalDerivation D ^ k) (Pi.single j 1) =
      (D.iteratedConnectionMatrix (c.connectionMatrix D) k).col j := by
  rw [FunLike.coe_pow_eq_iterate]
  exact D.iterate_apply_single_one_eq_col (c.evalDerivation_apply_eq_add_mulVec D) k j

/-- *The matrix formula for the {lean}`p`-curvature.* On the free module $`\iota \to A`, the
{lean}`p`-curvature along {lean}`D` is the matrix $`\Gamma_p(D) - \Gamma(D^p)`, where $`\Gamma_k(D)`
is defined by $`\Gamma_0 = 1` and $`\Gamma_{k + 1} = D(\Gamma_k) + \Gamma(D) \Gamma_k` with
{lean}`D` applied entrywise. -/
theorem pCurvature_eq_toLin' (p : ℕ) [ExpChar A p] (D : Derivation R A A) :
    c.pCurvature p D = Matrix.toLin'
      (D.iteratedConnectionMatrix (c.connectionMatrix D) p - c.connectionMatrix (D.pPow p)) := by
  ext j i
  simp [evalDerivation_pow_apply_single_one]

/-- On the free module $`\iota \to A`, the {lean}`p`-curvature along {lean}`D` vanishes exactly when
$`\Gamma_p(D) = \Gamma(D^p)`. -/
theorem pCurvature_eq_zero_iff_iteratedConnectionMatrix_eq (p : ℕ) [ExpChar A p]
    (D : Derivation R A A) :
    c.pCurvature p D = 0 ↔
      D.iteratedConnectionMatrix (c.connectionMatrix D) p = c.connectionMatrix (D.pPow p) := by
  rw [pCurvature_eq_toLin', LinearEquiv.map_eq_zero_iff, sub_eq_zero]

end Matrix

section RankOne

variable (c : ModuleConnection (KaehlerDifferential.D R A) A)

/-- A connection on {lean}`A` acts along {lean}`D` as $`D + \omega(D)`, where
$`\omega(D) = \nabla_D 1` and $`\omega(D)` stands for multiplication by it. -/
theorem evalDerivation_eq_add_mulLeft (D : Derivation R A A) :
    c.evalDerivation D = D.toLinearMap + LinearMap.mulLeft R (c.evalDerivation D 1) := by
  ext b
  simpa [mul_comm, add_comm] using c.evalDerivation_leibniz D b 1

/-- *The {lean}`p`-curvature of a connection on {lean}`A`.* In characteristic {lean}`p`, the
{lean}`p`-curvature along {lean}`D` of a connection on {lean}`A` is multiplication by
$`\omega(D)^p + D^{[p - 1]}(\omega(D)) - \omega(D^{[p]})`, where $`\omega(D) = \nabla_D 1`. -/
theorem pCurvature_eq_mulLeft (p : ℕ) [Fact p.Prime] [CharP A p] (D : Derivation R A A) :
    c.pCurvature p D = LinearMap.mulLeft A
      (c.evalDerivation D 1 ^ p + D^[p - 1] (c.evalDerivation D 1) -
        c.evalDerivation (D.pPow p) 1) := by
  apply LinearMap.restrictScalars_injective R
  rw [pCurvature_restrictScalars]
  conv_lhs => rw [c.evalDerivation_eq_add_mulLeft D, c.evalDerivation_eq_add_mulLeft (D.pPow p),
    Derivation.rankOne_pCurvature_eq]
  ext b
  simp

end RankOne

end TauCeti.ModuleConnection
