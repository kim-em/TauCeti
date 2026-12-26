/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- `Matrix.GeneralLinearGroup.diagonal` occurs in the statements below.
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel
-- Non-public: the determinants of the levels of `GL₂` over a commutative ring, used only in the
-- proofs.
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Congruence.Level.Determinant
-- Non-public: the determinants of the reduction kernel, used only in the proofs.
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import scripts.DocRoles

set_option doc.verso true

/-!
# Determinants of the congruence levels of $`\operatorname{GL}_2(\mathbb{A}_f)`

Over the finite adeles of a Dedekind domain $`R` with fraction field $`K`, with {forward_lean}`Ô`
the integral adeles, the determinants of the levels of $`\operatorname{GL}_2` over a commutative
ring ({name}`TauCeti.GL2K1.map_det`, {name}`TauCeti.GL2K0.map_det`) and of the reduction kernel
({name}`Matrix.GeneralLinearGroup.map_det_ker_map_quotientMk`), transported along the inclusion
$`\operatorname{GL}_2(\hat{O}) \to \operatorname{GL}_2(\mathbb{A}_f)`
({name}`IsDedekindDomain.FiniteAdeleRing.map_det_map_integralGL`), give for every ideal $`N` of
$`R`:

* $`\det K_0(N) = \det K_1(N) = \hat{O}^\times`, the everywhere-integral units
  $`\operatorname{integralUnits}(R, K)` of $`\mathbb{A}_f`;
* $`\det K(N) = \{x \in \hat{O}^\times : x \equiv 1 \bmod N\hat{O}\}`.

For $`R = \mathbb{Z}` these are the determinants of $`K_0(N)`, $`K_1(N)` and $`K(N)` in
$`\operatorname{GL}_2(\hat{\mathbb{Z}})`.

## Main results

* {forward}`IsDedekindDomain.FiniteAdeleRing.map_det_level1`,
  {forward}`IsDedekindDomain.FiniteAdeleRing.map_det_level0`:
  $`\det K_1(N) = \det K_0(N) = \hat{O}^\times`.
* {forward}`IsDedekindDomain.FiniteAdeleRing.map_det_principalLevel`:
  $`\det K(N) = \{x \in \hat{O}^\times : x \equiv 1 \bmod N\hat{O}\}`.
* {forward}`IsDedekindDomain.FiniteAdeleRing.integralGL_diagGL_mem_level1`: for
  $`u \in \hat{O}^\times`, $`\operatorname{diag}(u, 1)` lies in $`K_1(N) \subseteq K_0(N)`.

## References

* J. S. Milne, _Introduction to Shimura varieties_, revision of 16 September 2017, Lemma 5.13,
  p. 57.
-/

public section

open Matrix

namespace IsDedekindDomain.FiniteAdeleRing

open TauCeti

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
variable (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]

/-- *$`\det K_1(N) = \hat{O}^\times`*: the determinants of $`K_1(N)` are the everywhere-integral
units. -/
theorem map_det_level1 (N : Ideal R) :
    (level1 K N).map GeneralLinearGroup.det = integralUnits R K := by
  rw [level1_def, map_det_map_integralGL, GL2K1.map_det, ← MonoidHom.range_eq_map,
    range_units_map_val_eq_integralUnits]

/-- *$`\det K_0(N) = \hat{O}^\times`*: the determinants of $`K_0(N)` are the everywhere-integral
units. -/
theorem map_det_level0 (N : Ideal R) :
    (level0 K N).map GeneralLinearGroup.det = integralUnits R K := by
  rw [level0_def, map_det_map_integralGL, GL2K0.map_det, ← MonoidHom.range_eq_map,
    range_units_map_val_eq_integralUnits]

/-- *$`\det K(N) = \{x \in \hat{O}^\times : x \equiv 1 \bmod N\hat{O}\}`*: the determinants of the
principal level $`K(N)` are the images in $`\mathbb{A}_f^\times` of the units of the integral adeles
congruent to $`1` modulo $`N\hat{O}`. -/
theorem map_det_principalLevel (N : Ideal R) :
    (principalLevel K (Fin 2) N).map GeneralLinearGroup.det =
      (Units.map (Ideal.Quotient.mk (completedIdeal K N) :
          integralAdeles R K →* integralAdeles R K ⧸ completedIdeal K N)).ker.map
        (Units.map ((integralAdeles R K).val.toRingHom : integralAdeles R K →* 𝔸ᶠ[R, K])) := by
  rw [principalLevel_eq_map_ker, map_det_map_integralGL,
    GeneralLinearGroup.map_det_ker_map_quotientMk]

variable {K}

/-- For a unit {lean}`u` of the integral adeles, $`\operatorname{diag}(u, 1)` lies in $`K_1(N)`. -/
theorem integralGL_diagGL_mem_level1 (N : Ideal R) (u : (integralAdeles R K)ˣ) :
    integralGL K (Fin 2) (GeneralLinearGroup.diagonal ![u, 1]) ∈ level1 K N := by
  rw [level1_def]
  exact Subgroup.mem_map_of_mem _ (GL2K1.diagGL_mem _ u)

/-- For a unit {lean}`u` of the integral adeles, $`\operatorname{diag}(u, 1)` lies in $`K_0(N)`. -/
theorem integralGL_diagGL_mem_level0 (N : Ideal R) (u : (integralAdeles R K)ˣ) :
    integralGL K (Fin 2) (GeneralLinearGroup.diagonal ![u, 1]) ∈ level0 K N :=
  level1_le_level0 K N (integralGL_diagGL_mem_level1 N u)

end IsDedekindDomain.FiniteAdeleRing
