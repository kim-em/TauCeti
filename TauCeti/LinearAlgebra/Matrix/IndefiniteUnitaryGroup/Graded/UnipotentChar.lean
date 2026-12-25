/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.AddChar
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.Bessel.Group
import scripts.DocRoles

set_option doc.verso true

/-!
# The unipotent character of a graded hermitian form

Let $`R` be a commutative ring with an involution, $`J` =
{forward_lean (ns := TauCeti)}`TauCeti.gradedGram X s N` the graded Gram matrix on
{forward_lean}`X ⊕ Fin s`, $`\mathfrak{e}` =
{forward_lean (ns := TauCeti)}`TauCeti.gradedShift X s N c` its shift for a constant $`c`, and
$`\psi : \operatorname{AddChar}(R, M)` an additive character. The *unipotent character* is the
function $`\psi_U(g) = \psi(tr(\mathfrak{e}(g)))` on the isometries $`g` of $`J`
({forward}`TauCeti.gradedUnipotentChar`). For $`\psi` the standard character of the adeles of a CM
field $`E` twisted by $`j / 2` (that is, $`\operatorname{mulShift}(\psi, j / 2)`), this is the
character $`u \mapsto \psi(j / 2 \cdot \operatorname{tr}(\mathfrak{e}(u)))` of the unipotent group
of a graded hermitian space by which the Bessel and Fourier–Jacobi models of automorphic forms
transform, in the unfolding of a period of a theta lift along the flag of the grades.

Since the shift lowers the grade by exactly two, $`tr(\mathfrak{e}(A))` only sees the entries of
$`A` that raise the grade by exactly two. Hence:

* $`\psi_U` is multiplicative on the second term $`U^{\ge2}` of the degree filtration of the
  unipotent group of the grades ({name}`TauCeti.gradedUnipotentFiltration` $`X`, $`s`, $`N`, $`2`),
  the isometries $`g` for which $`g - 1` raises the grade by at least two
  ({forward}`TauCeti.gradedUnipotentChar_mul`); it is the character
  {forward}`TauCeti.gradedUnipotentCharHom` of that group. For a string of odd length this group is
  the whole unipotent group of the grades ({name}`TauCeti.gradedUnipotentFiltration_two`).
* $`\psi_U` is invariant under conjugation by every isometry commuting with the shift, in particular
  by the copy of $`U(X)` embedded as the $`X`-block
  ({forward}`TauCeti.gradedUnipotentChar_gradedInclusion_mul_mul_inv`).
* $`\psi_U` is trivial at every isometry whose matrix, like the constants $`N` and $`c`, comes from
  a subring $`K` along a ring homomorphism $`f` from $`K` to $`R` on which $`\psi` is trivial
  ({forward}`TauCeti.gradedUnipotentChar_eq_one_of_coe_eq_map`); for the adeles of $`E` and $`K = E`
  these are the rational points.
* $`\psi_U` is continuous when $`\psi` is ({forward}`TauCeti.continuous_gradedUnipotentChar`).

## Main definitions

* {forward}`TauCeti.gradedUnipotentChar`, applied to $`X`, $`s`, $`N`, $`c` and $`\psi`: the
  function $`g \mapsto \psi(\operatorname{tr}(\mathfrak{e}(g)))`.
* {forward}`TauCeti.gradedUnipotentCharHom`, applied to the same arguments: its restriction to
  $`U^{\ge2}`, as a homomorphism.

## Main results

* {name}`TauCeti.trace_gradedShift_mul_mul`:
  $`tr(\mathfrak{e}(A(B))) = tr(\mathfrak{e}(A)) + tr(\mathfrak{e}(B))` when $`A - 1` and $`B - 1`
  raise the grade by $`d` and $`d'` with $`2 < d + d'`.
* {forward}`TauCeti.gradedUnipotentChar_mul`: the corresponding multiplicativity of $`\psi_U`.
* {forward}`TauCeti.gradedUnipotentChar_mul_mul_inv`,
  {forward}`TauCeti.gradedUnipotentChar_gradedInclusion_mul_mul_inv`: invariance under conjugation.
* {forward}`TauCeti.gradedUnipotentChar_eq_one_of_coe_eq_map`: triviality on rational points.
* {forward}`TauCeti.continuous_gradedUnipotentChar`: continuity.

## References

* grh-lean, https://github.com/lsernau/grh-lean, file src/Lib/Weil/Periods/Equivariant.lean
  (declarations New.Grading.unipotentChar, the source's multiplicativity lemma for unipotentChar,
  the source's triviality lemma at points of Gamma, the source's conjugation-invariance lemma, the
  source's lemma on the trace of the shift of a product, the source's lemma that the shift commutes
  with the rational coordinate matrix of the inclusion of X); Apache 2.0, Copyright 2026 Anthropic,
  PBC. The statements follow these declarations, recast for the isometries of the graded Gram matrix
  over any commutative ring with involution and any additive character; the proof of
  multiplicativity here uses the degree bound on $`\mathfrak{e} (A - 1) (B - 1)` instead of the
  degree-two part of a matrix.
* W. T. Gan, B. H. Gross and D. Prasad, *Symplectic local root numbers, central critical
  L-values, and restriction problems in the representation theory of classical groups*,
  Astérisque 346 (2012), Section 12, for the generic characters of the unipotent radicals of
  Bessel subgroups.
-/

public section

open Matrix

namespace TauCeti

/-! ### The unipotent character -/

section Char

variable {R : Type*} [CommRing R] [StarRing R] {X : Type*} [Fintype X] [DecidableEq X] {s : ℕ}
  {N : R} {M : Type*} [Monoid M]

variable (X s N) in
/-- The *unipotent character* $`\psi_U(g) = \psi(tr(\mathfrak{e}(g)))` of the graded Gram matrix,
for the shift $`\mathfrak{e} = \operatorname{gradedShift}(X, s, N, c)` and an additive character
{lean}`ψ`; it is multiplicative on the isometries {lean}`g` for which $`g - 1` raises the grade by
at least two ({forward}`gradedUnipotentChar_mul`). -/
def gradedUnipotentChar (c : R) (ψ : AddChar R M) (g : unitaryGroupOf (gradedGram X s N)) : M :=
  ψ (gradedShift X s N c * ((g : GL (X ⊕ Fin s) R) : Matrix (X ⊕ Fin s) (X ⊕ Fin s) R)).trace

variable {c : R} {ψ : AddChar R M}

/-- Unfolding {name}`TauCeti.gradedUnipotentChar`. -/
theorem gradedUnipotentChar_apply (g : unitaryGroupOf (gradedGram X s N)) :
    gradedUnipotentChar X s N c ψ g =
      ψ (gradedShift X s N c * ((g : GL (X ⊕ Fin s) R) : Matrix (X ⊕ Fin s) (X ⊕ Fin s) R)).trace :=
  (rfl)

/-- The unipotent character is $`1` at the identity, since the shift has trace zero. -/
@[simp]
theorem gradedUnipotentChar_one : gradedUnipotentChar X s N c ψ 1 = 1 := by
  simp [gradedUnipotentChar_apply]

/-- *Multiplicativity of the unipotent character.* If $`g - 1` and $`h - 1` raise the grade by at
least {lean}`d` and {lean}`d'` with $`2 < d + d'`, then $`\psi_U(g h) = \psi_U(g) \psi_U(h)`. -/
theorem gradedUnipotentChar_mul {d d' : ℤ} (hdd' : 2 < d + d')
    {g h : unitaryGroupOf (gradedGram X s N)}
    (hg : RaisesDegree (gradedGrade X s) d
      (((g : GL (X ⊕ Fin s) R) : Matrix (X ⊕ Fin s) (X ⊕ Fin s) R) - 1))
    (hh : RaisesDegree (gradedGrade X s) d'
      (((h : GL (X ⊕ Fin s) R) : Matrix (X ⊕ Fin s) (X ⊕ Fin s) R) - 1)) :
    gradedUnipotentChar X s N c ψ (g * h) =
      gradedUnipotentChar X s N c ψ g * gradedUnipotentChar X s N c ψ h := by
  simp only [gradedUnipotentChar_apply, Subgroup.coe_mul, Units.val_mul,
    trace_gradedShift_mul_mul N c hdd' hg hh, AddChar.map_add_eq_mul]

variable (X s N c ψ) in
/-- The unipotent character as a character of the second term $`U^{\ge2}` of the degree filtration
of the unipotent group of the grades. -/
def gradedUnipotentCharHom : gradedUnipotentFiltration X s N 2 →* M where
  toFun g := gradedUnipotentChar X s N c ψ g
  map_one' := gradedUnipotentChar_one
  map_mul' g h := gradedUnipotentChar_mul (d := 2) (d' := 2) (by norm_num)
    (mem_gradedUnipotentFiltration_iff.1 g.property).2
    (mem_gradedUnipotentFiltration_iff.1 h.property).2

@[simp]
theorem gradedUnipotentCharHom_apply (g : gradedUnipotentFiltration X s N 2) :
    gradedUnipotentCharHom X s N c ψ g = gradedUnipotentChar X s N c ψ g :=
  (rfl)

/-- The unipotent character is invariant under conjugation by an isometry whose matrix commutes
with the shift. -/
theorem gradedUnipotentChar_mul_mul_inv {r : unitaryGroupOf (gradedGram X s N)}
    (hr : Commute (gradedShift X s N c)
      ((r : GL (X ⊕ Fin s) R) : Matrix (X ⊕ Fin s) (X ⊕ Fin s) R))
    (g : unitaryGroupOf (gradedGram X s N)) :
    gradedUnipotentChar X s N c ψ (r * g * r⁻¹) = gradedUnipotentChar X s N c ψ g := by
  simp only [gradedUnipotentChar_apply, Subgroup.coe_mul, Units.val_mul, Subgroup.coe_inv]
  congr 1
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hr.eq,
    Matrix.mul_assoc _ (gradedShift X s N c), trace_units_conj (r : GL (X ⊕ Fin s) R)]

/-- The unipotent character is invariant under conjugation by the image of $`U(X)`. -/
theorem gradedUnipotentChar_gradedInclusion_mul_mul_inv (a : unitaryGroup X R)
    (g : unitaryGroupOf (gradedGram X s N)) :
    gradedUnipotentChar X s N c ψ
        (gradedInclusion X s N a * g * (gradedInclusion X s N a)⁻¹) =
      gradedUnipotentChar X s N c ψ g :=
  gradedUnipotentChar_mul_mul_inv (by
    rw [coe_gradedInclusion]
    exact commute_gradedShift_fromBlocks N c _) g

/-- *The unipotent character is trivial on rational points.* Let {lean}`f : K →+* R` be a ring
homomorphism on whose image {lean}`ψ` is trivial, and let {lean}`N`, {lean}`c` and the matrix of
{lean}`g` come from {lean}`K` along {lean}`f`. Then $`\psi_U (g) = 1`. -/
theorem gradedUnipotentChar_eq_one_of_coe_eq_map {K : Type*} [Ring K] (f : K →+* R)
    (hψ : ∀ x, ψ (f x) = 1) {N₀ c₀ : K} (hN : f N₀ = N) (hc : f c₀ = c)
    {g : unitaryGroupOf (gradedGram X s N)} {A : Matrix (X ⊕ Fin s) (X ⊕ Fin s) K}
    (hA : ((g : GL (X ⊕ Fin s) R) : Matrix (X ⊕ Fin s) (X ⊕ Fin s) R) = A.map f) :
    gradedUnipotentChar X s N c ψ g = 1 := by
  have htrace : (gradedShift X s N c *
      ((g : GL (X ⊕ Fin s) R) : Matrix (X ⊕ Fin s) (X ⊕ Fin s) R)).trace =
      f (gradedShift X s N₀ c₀ * A).trace := by
    rw [hA, ← hN, ← hc, ← gradedShift_map, ← Matrix.map_mul, AddMonoidHom.map_trace]
  rw [gradedUnipotentChar_apply, htrace, hψ]

/-- The unipotent character is continuous when the additive character is. -/
@[fun_prop]
theorem continuous_gradedUnipotentChar [TopologicalSpace R] [ContinuousAdd R] [ContinuousMul R]
    [TopologicalSpace M] (hψ : Continuous ψ) : Continuous (gradedUnipotentChar X s N c ψ) := by
  have hval : Continuous fun g : unitaryGroupOf (gradedGram X s N) ↦
      ((g : GL (X ⊕ Fin s) R) : Matrix (X ⊕ Fin s) (X ⊕ Fin s) R) :=
    Units.continuous_val.comp continuous_subtypeVal
  exact hψ.comp (continuous_const.matrix_mul hval).matrix_trace

end Char

end TauCeti
