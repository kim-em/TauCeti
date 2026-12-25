/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Neighbor.Index
import scripts.DocRoles

set_option doc.verso true

/-!
# The modulus of the vacuum coefficient

Let $`E` be a CM field, $`L = \hat{O}^i` the standard lattice
({name}`IsDedekindDomain.FiniteAdeleRing.piIntegralAdeles`) in the finite adeles $`\mathbb{A}_f^i`,
and $`G_f` the finite adelic unitary group ({name}`TauCeti.finiteAdelicUnitaryGroup`). The _vacuum
coefficient_ of a finite point $`g \in G_f` for an exponent $`M` and a character $`b` of the
norm-one adeles is the number $`(b(\det g) \cdot \Delta(g)^M)^{-1}`, where $`\Delta(g)` is the
finite multiplier of $`g`; since $`|b(\det g)| = 1` and the squared modulus of the multiplier is the
lattice index $`[L : L \cap g^{-1}L]`, the modulus of the vacuum coefficient is
$`[L : L \cap g^{-1}L]^{-M/2}`, independently of $`b`. This file defines that modulus in the index
form used throughout this library ({forward}`TauCeti.finiteAdelicUnitaryGroup.vacuumCoeffNorm`) and
proves its basic laws: it is positive and at most $`1`, it equals $`1` on the integral subgroup
$`K_0`, and it is unchanged when $`g` is multiplied on either side by elements of $`K_0`. The value
$`1` on $`K_0` follows from the characterisation of index $`1` by membership in $`K_0`
({name}`TauCeti.finiteAdelicUnitaryGroup.relIndexLattice_eq_one_iff`), and the invariance under
multiplication by $`K_0` on either side rests on the invariance of the lattice index itself under
such multiplication ({name}`TauCeti.finiteAdelicUnitaryGroup.relIndexLattice_mul_left_of_mem` and
{name}`TauCeti.finiteAdelicUnitaryGroup.relIndexLattice_mul_right_of_mem` in
{module}`TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Neighbor.Index`), the index form of
the corresponding invariance of the multiplier. Finally, a drop of the lattice index by a factor
$`r` bounds the modulus by $`r^{-M/2}` times the modulus at the lower index.

## Attribution

The invariance of the coefficient under integral points on both sides and its value $`1` at integral
points follow the source's lemma on the multiplier of a point multiplied on both sides by points of
the standard level, the source's lemma on the vacuum coefficient of a point multiplied on both sides
by integral points and the source's lemma that the vacuum coefficient equals $`1` at integral points
in the file [src/Lib/SiegelWeil/UnramifiedSeries/VacuumCoefficients.lean][VacuumCoefficients] of
grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), with the
multiplier replaced throughout by the lattice index $`[L : L \cap g^{-1}L]`, whose square root is
its modulus. The modulus formula is [New.SiegelWeil.norm\_vacuumCoeff][VacuumCoefficients-191] of
the same file, read in the index form.

{forward}`TauCeti.finiteAdelicUnitaryGroup.vacuumCoeffNorm_le_rpow_mul_of_mul_relIndexLattice_le` is
adapted from the source's lemma bounding the norm of the vacuum coefficient when the squared
multiplier drops by a factor in the same file of grh-lean (at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1]), with the squared modulus of the
multiplier read as the lattice index.

[VacuumCoefficients]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/SiegelWeil/UnramifiedSeries/VacuumCoefficients.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[VacuumCoefficients-191]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/SiegelWeil/UnramifiedSeries/VacuumCoefficients.lean#L191
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Matrix NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing

namespace TauCeti.finiteAdelicUnitaryGroup

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]

/-- The *modulus of the vacuum coefficient* of a finite point $`g \in G_f` for the exponent
{lean}`M`: the number $`[L : L \cap g^{-1}L]^{-M/2}`, where $`L = \hat{O}^i` is the standard
lattice. It is the modulus of the vacuum coefficient $`(b(\det g) \cdot \Delta(g)^M)^{-1}` for every
character $`b` of the norm-one adeles, since $`|b(\det g)| = 1` and the squared modulus of the
multiplier $`\Delta(g)` is the lattice index. -/
def vacuumCoeffNorm (M : ℕ) (g : finiteAdelicUnitaryGroup E ι) : ℝ :=
  (relIndexLattice g : ℝ) ^ (-(M : ℝ) / 2)

/-- The defining formula of the modulus of the vacuum coefficient. -/
theorem vacuumCoeffNorm_def (M : ℕ) (g : finiteAdelicUnitaryGroup E ι) :
    vacuumCoeffNorm M g = (relIndexLattice g : ℝ) ^ (-(M : ℝ) / 2) :=
  (rfl)

/-- The modulus of the vacuum coefficient is positive. -/
theorem vacuumCoeffNorm_pos (M : ℕ) (g : finiteAdelicUnitaryGroup E ι) :
    0 < vacuumCoeffNorm M g :=
  Real.rpow_pos_of_pos (by exact_mod_cast relIndexLattice_pos g) _

/-- The modulus of the vacuum coefficient is at most $`1`: the lattice index is at
least $`1` and the exponent is nonpositive. -/
theorem vacuumCoeffNorm_le_one (M : ℕ) (g : finiteAdelicUnitaryGroup E ι) :
    vacuumCoeffNorm M g ≤ 1 := by
  apply Real.rpow_le_one_of_one_le_of_nonpos
  · exact_mod_cast relIndexLattice_pos g
  · exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg M)) (by norm_num)

/-- The modulus of the vacuum coefficient for exponent $`0` is $`1`. -/
@[simp]
theorem vacuumCoeffNorm_zero (g : finiteAdelicUnitaryGroup E ι) :
    vacuumCoeffNorm 0 g = 1 := by
  simp [vacuumCoeffNorm]

/-- The modulus of the vacuum coefficient of the identity is $`1`. -/
theorem vacuumCoeffNorm_one (M : ℕ) :
    vacuumCoeffNorm M (1 : finiteAdelicUnitaryGroup E ι) = 1 := by
  simp [vacuumCoeffNorm]

/-- The modulus of the vacuum coefficient of an integral finite point is $`1`. -/
@[simp]
theorem vacuumCoeffNorm_eq_one_of_mem_integralAdelicUnitaryGroup
    {g : finiteAdelicUnitaryGroup E ι} (hg : g ∈ integralAdelicUnitaryGroup E ι) (M : ℕ) :
    vacuumCoeffNorm M g = 1 := by
  rw [vacuumCoeffNorm_def, relIndexLattice_eq_one_iff.2 hg]
  simp

/-- Multiplication by integral finite points on either side does not change the
modulus of the vacuum coefficient: for $`k, k' \in K_0` and any $`g \in G_f`, the
coefficient of $`k \cdot g \cdot k'` has the same modulus as that of {lean}`g`. -/
theorem vacuumCoeffNorm_mul_mul_of_mem_integralAdelicUnitaryGroup
    {k k' : finiteAdelicUnitaryGroup E ι} (hk : k ∈ integralAdelicUnitaryGroup E ι)
    (hk' : k' ∈ integralAdelicUnitaryGroup E ι) (M : ℕ) (g : finiteAdelicUnitaryGroup E ι) :
    vacuumCoeffNorm M (k * g * k') = vacuumCoeffNorm M g := by
  rw [vacuumCoeffNorm_def, vacuumCoeffNorm_def, mul_assoc,
    relIndexLattice_mul_left_of_mem hk, relIndexLattice_mul_right_of_mem hk']

/-- The squared modulus of the vacuum coefficient is the lattice index to the
power $`-M`: $`|\operatorname{mc}_{M,b}(g)|^2 = [L : L \cap g^{-1}L]^{-M}`. -/
theorem vacuumCoeffNorm_sq (M : ℕ) (g : finiteAdelicUnitaryGroup E ι) :
    (vacuumCoeffNorm M g) ^ 2 = (relIndexLattice g : ℝ) ^ (-(M : ℝ)) := by
  have hpos : (0 : ℝ) ≤ (relIndexLattice g : ℝ) := by positivity
  rw [vacuumCoeffNorm_def, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hpos]
  congr 1
  ring

/-- A drop of the lattice index by a factor $`r > 0`,
$`r \cdot [L : L \cap g'^{-1}L] \le [L : L \cap g^{-1}L]`, bounds the modulus of the vacuum
coefficient of {lean}`g` by $`r^{-M/2}` times that of {lean}`g'`. So across a neighbour step, which
lowers the index by the factor $`q_w`, the coefficient before the step is at most $`q_w^{-M/2}`
times the coefficient after it. -/
theorem vacuumCoeffNorm_le_rpow_mul_of_mul_relIndexLattice_le (M : ℕ)
    {g g' : finiteAdelicUnitaryGroup E ι} {r : ℝ} (hr : 0 < r)
    (h : r * relIndexLattice g' ≤ relIndexLattice g) :
    vacuumCoeffNorm M g ≤ r ^ (-(M : ℝ) / 2) * vacuumCoeffNorm M g' := by
  have hg' : (0 : ℝ) < relIndexLattice g' := by exact_mod_cast relIndexLattice_pos g'
  rw [vacuumCoeffNorm_def, vacuumCoeffNorm_def, ← Real.mul_rpow hr.le hg'.le]
  exact Real.rpow_le_rpow_of_nonpos (mul_pos hr hg') h
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (Nat.cast_nonneg M)) zero_le_two)

end TauCeti.finiteAdelicUnitaryGroup

end
