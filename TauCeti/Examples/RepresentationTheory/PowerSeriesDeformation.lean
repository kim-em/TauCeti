/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- `Matrix.GeneralLinearGroup.map_upperRightHom`.
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
-- `Matrix.GeneralLinearGroup.mem_range_map_iff_det_mem_range`.
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unique
public import Mathlib.RingTheory.PowerSeries.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# A power-series deformation that is not conjugate to a constant one

Over a commutative ring $`K`, a representation $`\rho` of $`G` in $`\operatorname{GL}_r(K[\![t]\!])`
(a monoid homomorphism from $`G` to $`\operatorname{GL}_r(K[\![t]\!])`) is _constant_ when it takes
values in the constant matrices $`\operatorname{GL}_r(K) \subseteq \operatorname{GL}_r(K[\![t]\!])`,
the image of {name}`Matrix.GeneralLinearGroup.map` applied to {name}`PowerSeries.C`. These examples
accompany the constancy criterion of A. Landesman and D. Litt, _Canonical representations of surface
groups_, Ann. of Math. 199 (2024), Proposition 3.2.1, pp. 21–23 (arXiv:2205.15352v4), which gives
conditions under which a constant-determinant deformation of a representation over
$`\mathbb{C}[\![t]\!]` is conjugate to a constant one.

* The representation $`\rho_\infty` of $`\mathbb{Z}` in $`\operatorname{GL}_2(K[\![t]\!])` (a monoid
  homomorphism from $`\mathbb{Z}` to $`\operatorname{GL}_2(K[\![t]\!])`),
  $`n \mapsto [[1, t], [0, 1]]^n` ({forward}`TauCeti.Examples.PowerSeriesDeformation.ρ`), reduces to
  the trivial representation modulo $`t`
  ({forward (full := TauCeti.Examples.PowerSeriesDeformation.map_constantCoeff_comp_ρ)}`map_constantCoeff_comp_ρ`)
  and has determinant $`1`
  ({forward (full := TauCeti.Examples.PowerSeriesDeformation.det_comp_ρ)}`det_comp_ρ`). For
  nontrivial $`K`, no element of $`\operatorname{GL}_2(K[\![t]\!])` conjugates it into the constant
  matrices
  ({forward (full := TauCeti.Examples.PowerSeriesDeformation.not_exists_conj_mem_range_map_C)}`not_exists_conj_mem_range_map_C`):
  a constant conjugate of $`[[1, t], [0, 1]]` reduces to the identity modulo $`t`, so it is the
  identity, while $`[[1, t], [0, 1]] \ne 1`.
* In rank one, if $`\det(\rho_1(g))` is a constant unit then $`\rho_1 g` is a constant matrix, since
  a $`1 \times 1` matrix is its determinant. This is the case $`f` equal to {name}`PowerSeries.C` of
  {name}`Matrix.GeneralLinearGroup.mem_range_map_iff_det_mem_range`, spelled out below.
-/

public section

namespace TauCeti.Examples.PowerSeriesDeformation

open Matrix GeneralLinearGroup PowerSeries

variable {K : Type*} [CommRing K]

/-- The representation $`\rho_\infty` of $`\mathbb{Z}` in $`\operatorname{GL}_2(K[\![t]\!])` (a
monoid homomorphism from $`\mathbb{Z}` to $`\operatorname{GL}_2(K[\![t]\!])`),
$`n \mapsto [[1, t], [0, 1]]^n`. -/
noncomputable def ρ : Multiplicative ℤ →* GL (Fin 2) K⟦X⟧ :=
  zpowersHom _ (upperRightHom X)

@[simp]
theorem ρ_apply (n : Multiplicative ℤ) :
    ρ n = upperRightHom (Multiplicative.toAdd n • (X : K⟦X⟧)) := by
  rw [ρ, zpowersHom_apply, AddChar.map_zsmul_eq_zpow]

-- Not a simp lemma: `simp` proves it from `ρ_apply`.
theorem ρ_ofAdd_one : ρ (Multiplicative.ofAdd (1 : ℤ)) = upperRightHom (X : K⟦X⟧) := by
  simp [ρ]

/-- $`\rho_{\infty}` reduces to the trivial representation modulo $`t`. -/
theorem map_constantCoeff_comp_ρ :
    (GeneralLinearGroup.map constantCoeff).comp (ρ : Multiplicative ℤ →* GL (Fin 2) K⟦X⟧) = 1 := by
  ext1
  simp [-upperRightHom_apply, map_upperRightHom]

/-- $`\rho_{\infty}` has constant determinant $`1`. -/
theorem det_comp_ρ :
    GeneralLinearGroup.det.comp (ρ : Multiplicative ℤ →* GL (Fin 2) K⟦X⟧) = 1 := by
  ext1
  simp [Units.ext_iff]

/-- *$`\rho_{\infty}` is not conjugate over $`K[\![t]\!]` to a constant representation.* -/
theorem not_exists_conj_mem_range_map_C [Nontrivial K] :
    ¬ ∃ P : GL (Fin 2) K⟦X⟧, ∀ n,
      P * ρ n * P⁻¹ ∈ (GeneralLinearGroup.map (C : K →+* K⟦X⟧)).range := by
  rintro ⟨P, hP⟩
  obtain ⟨A, hA⟩ := hP (Multiplicative.ofAdd 1)
  rw [ρ_ofAdd_one] at hA
  -- Reducing modulo `t`, the constant matrix `A` is the identity.
  have hA1 : A = 1 := by
    simpa [-upperRightHom_apply, map_upperRightHom, GeneralLinearGroup.ext_iff] using
      congrArg (GeneralLinearGroup.map (constantCoeff : K⟦X⟧ →+* K)) hA
  rw [hA1, map_one, eq_comm, mul_inv_eq_one, mul_eq_left] at hA
  exact X_ne_zero (injective_upperRightHom (hA.trans (AddChar.map_zero_eq_one _).symm))

-- The rank-one case: a constant determinant at `g` makes `ρ₁ g` constant.
example {G : Type*} [Monoid G] (ρ₁ : G →* GL (Fin 1) K⟦X⟧) (g : G)
    (h : GeneralLinearGroup.det (ρ₁ g) ∈ (Units.map ((C : K →+* K⟦X⟧) : K →* K⟦X⟧)).range) :
    ρ₁ g ∈ (GeneralLinearGroup.map (C : K →+* K⟦X⟧)).range :=
  (mem_range_map_iff_det_mem_range (C : K →+* K⟦X⟧) (ρ₁ g)).2 h

end TauCeti.Examples.PowerSeriesDeformation
