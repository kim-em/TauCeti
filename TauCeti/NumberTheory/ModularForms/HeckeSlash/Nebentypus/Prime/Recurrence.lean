/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.HeckeSlash.Nebentypus.Scalar
public import TauCeti.NumberTheory.ModularForms.Parity
import scripts.DocRoles

set_option doc.verso true

/-!
# The prime-power recurrence of the Hecke ring on the character spaces

For $`p` coprime to $`N` the Hecke ring satisfies $`T_{p^{r+2}} = T_p T_{p^{r+1}} - p S_p T_{p^r}`
({name (full := HeckeRing.GL2.heckeTGeneratorRecGamma0_succ_succ)}`heckeTGeneratorRecGamma0_succ_succ`).
The scalar coset $`S_p` acts on the character space by $`\chi(p) p^{k-2}`
({name (full := HeckeRing.GL2.heckeRingHomCharSpace_heckeTScalarGamma0)}`heckeRingHomCharSpace_heckeTScalarGamma0`,
{module}`TauCeti.NumberTheory.ModularForms.HeckeSlash.Nebentypus.Scalar`), so $`p \cdot S_p` acts by
$`\chi(p) p^{k-1}` and transporting the recurrence along the ring homomorphism gives
$`T_{p^{r+2}} = T_p \circ T_{p^{r+1}} - \chi(p) p^{k-1} \cdot T_{p^r}` on $`M_k(N, \chi)` and on
$`S_k(N, \chi)`.

{module -checked}`TauCeti.NumberTheory.ModularForms.HeckeSlash.Nebentypus.Prime.Power` consumes the
pointwise forms to compute Fourier coefficients of $`T_{p^r}`, and
{module -checked}`TauCeti.NumberTheory.ModularForms.Newforms.RingEigenvalue` to derive the
recurrence for the eigenvalues of a newform.

## Main results

* {forward}`HeckeRing.GL2.heckeRingHomCharSpace_heckeTGeneratorRecGamma0_succ_succ` and its
  pointwise form
  {forward}`HeckeRing.GL2.heckeRingHomCharSpace_heckeTGeneratorRecGamma0_succ_succ_apply`:
  the two-step recurrence on $`M_k(N, \chi)`.
* {forward}`HeckeRing.GL2.heckeRingHomCuspCharSpace_heckeTGeneratorRecGamma0_succ_succ` and its
  pointwise form
  {forward}`HeckeRing.GL2.heckeRingHomCuspCharSpace_heckeTGeneratorRecGamma0_succ_succ_apply`:
  the same recurrence on $`S_k(N, \chi)`.
-/

public section

open Matrix Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup DoubleCoset TauCeti
  HeckeRing.GLn

open scoped MatrixGroups ModularForm Pointwise

namespace HeckeRing.GL2

variable {N : ℕ} [NeZero N] {p : ℕ} (k : ℤ) (χ : (ZMod N)ˣ →* ℂˣ)

/-- *The recurrence, transported to the character space.* For {lean}`p` coprime to {lean}`N`,
$`T_{p^{r+2}} = T_p \circ T_{p^{r+1}} - \chi(p) p^{k-1} \cdot T_{p^r}` as endomorphisms of
$`M_k(N, \chi)`: the image of {name}`heckeTGeneratorRecGamma0_succ_succ` under the ring
homomorphism, with the scalar coset acting by $`\chi(p) p^{k-2}`
({name}`heckeRingHomCharSpace_heckeTScalarGamma0`), so that $`p \cdot S_p` acts by
$`\chi(p) p^{k-1}`. The degenerate index $`p = 0` is covered by junk values: it forces $`N = 1`, and
then either $`k \ne 1` and the scalar $`0^{k - 1}` vanishes, or $`k = 1` and the space is trivial.
-/
theorem heckeRingHomCharSpace_heckeTGeneratorRecGamma0_succ_succ
    (hpN : Nat.Coprime p N) (r : ℕ) :
    heckeRingHomCharSpace k χ (heckeTGeneratorRecGamma0 N p (r + 2)) =
      heckeRingHomCharSpace k χ (heckeTGeneratorGamma0 N p) *
          heckeRingHomCharSpace k χ (heckeTGeneratorRecGamma0 N p (r + 1)) -
        ((χ (ZMod.unitOfCoprime p hpN) : ℂ) * (p : ℂ) ^ (k - 1)) •
          heckeRingHomCharSpace k χ (heckeTGeneratorRecGamma0 N p r) := by
  refine LinearMap.ext fun F ↦ ?_
  rw [heckeTGeneratorRecGamma0_succ_succ, map_sub, map_mul, map_mul, map_zsmul]
  rcases p.eq_zero_or_pos with rfl | hp
  · have hF : ((χ (ZMod.unitOfCoprime 0 hpN) : ℂ) * ((0 : ℕ) : ℂ) ^ (k - 1)) •
        heckeRingHomCharSpace k χ (heckeTGeneratorRecGamma0 N 0 r) F = 0 := by
      by_cases hk : k = 1
      · subst hk
        exact smul_eq_zero_of_right _ (Subtype.ext (TauCeti.ModularForm.eq_zero_of_odd_of_dvd_two
          (by rw [(Nat.coprime_zero_left N).mp hpN]; exact one_dvd 2) odd_one _))
      · rw [Nat.cast_zero, _root_.zero_zpow _ (sub_ne_zero.mpr hk), mul_zero, zero_smul]
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply, Nat.cast_zero,
      zero_smul, LinearMap.zero_apply, sub_zero]
    rw [Nat.cast_zero] at hF
    rw [hF, sub_zero]
  rw [heckeRingHomCharSpace_heckeTScalarGamma0 k χ p hp hpN]
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply,
    one_apply_eq_self, ← Int.cast_smul_eq_zsmul ℂ, smul_smul]
  congr 2
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hk : k - 1 = k - 2 + 1 := by ring
  rw [hk, zpow_add_one₀ hp0]
  push_cast
  ring

/-- *The recurrence at a form*: {name}`heckeRingHomCharSpace_heckeTGeneratorRecGamma0_succ_succ`
evaluated. This is the pointwise interface — the shape the coefficient formula of
{Lean.Doc.module -checked}`TauCeti.NumberTheory.ModularForms.HeckeSlash.Nebentypus.Prime.Power`
and the eigenvalue recurrence of
{Lean.Doc.module -checked}`TauCeti.NumberTheory.ModularForms.Newforms.RingEigenvalue` consume. -/
theorem heckeRingHomCharSpace_heckeTGeneratorRecGamma0_succ_succ_apply
    (hpN : Nat.Coprime p N) (F : modFormCharSpace k χ) (r : ℕ) :
    heckeRingHomCharSpace k χ (heckeTGeneratorRecGamma0 N p (r + 2)) F =
      heckeRingHomCharSpace k χ (heckeTGeneratorGamma0 N p)
          (heckeRingHomCharSpace k χ (heckeTGeneratorRecGamma0 N p (r + 1)) F) -
        ((χ (ZMod.unitOfCoprime p hpN) : ℂ) * (p : ℂ) ^ (k - 1)) •
          heckeRingHomCharSpace k χ (heckeTGeneratorRecGamma0 N p r) F := by
  rw [heckeRingHomCharSpace_heckeTGeneratorRecGamma0_succ_succ k χ hpN r]
  rfl

/-- *The recurrence on $`S_k(N, \chi)`*, as an equality of endomorphisms:
$`T_{p^{r+2}} = T_p \circ T_{p^{r+1}} - \chi(p) p^{k-1} \cdot T_{p^r}` on the cusp-form character
space. The modular statement transported along the inclusion of character spaces
({name}`cuspToModFormCharSpace_twistedHeckeSlashCuspFormCharLinearMap`), which is injective. -/
theorem heckeRingHomCuspCharSpace_heckeTGeneratorRecGamma0_succ_succ
    (hpN : Nat.Coprime p N) (r : ℕ) :
    heckeRingHomCuspCharSpace k χ (heckeTGeneratorRecGamma0 N p (r + 2)) =
      heckeRingHomCuspCharSpace k χ (heckeTGeneratorGamma0 N p) *
          heckeRingHomCuspCharSpace k χ (heckeTGeneratorRecGamma0 N p (r + 1)) -
        ((χ (ZMod.unitOfCoprime p hpN) : ℂ) * (p : ℂ) ^ (k - 1)) •
          heckeRingHomCuspCharSpace k χ (heckeTGeneratorRecGamma0 N p r) := by
  refine LinearMap.ext fun F ↦ ?_
  refine cuspToModFormCharSpace_injective k χ ?_
  simpa only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply, map_sub, map_smul,
    heckeRingHomCuspCharSpace_apply, heckeRingHomCharSpace_apply,
    cuspToModFormCharSpace_twistedHeckeSlashCuspFormCharLinearMap]
    using heckeRingHomCharSpace_heckeTGeneratorRecGamma0_succ_succ_apply k χ hpN _ r

/-- *The recurrence at a cusp form*:
{name}`heckeRingHomCuspCharSpace_heckeTGeneratorRecGamma0_succ_succ` evaluated. This is the
pointwise interface, the shape the coefficient formulas of
{Lean.Doc.module -checked}`TauCeti.NumberTheory.ModularForms.HeckeSlash.Nebentypus.Prime.Power` and
{Lean.Doc.module -checked}`TauCeti.NumberTheory.ModularForms.Newforms.RingEigenvalue` consume. -/
theorem heckeRingHomCuspCharSpace_heckeTGeneratorRecGamma0_succ_succ_apply
    (hpN : Nat.Coprime p N) (F : cuspFormCharSpace k χ) (r : ℕ) :
    heckeRingHomCuspCharSpace k χ (heckeTGeneratorRecGamma0 N p (r + 2)) F =
      heckeRingHomCuspCharSpace k χ (heckeTGeneratorGamma0 N p)
          (heckeRingHomCuspCharSpace k χ (heckeTGeneratorRecGamma0 N p (r + 1)) F) -
        ((χ (ZMod.unitOfCoprime p hpN) : ℂ) * (p : ℂ) ^ (k - 1)) •
          heckeRingHomCuspCharSpace k χ (heckeTGeneratorRecGamma0 N p r) F := by
  have h := heckeRingHomCuspCharSpace_heckeTGeneratorRecGamma0_succ_succ k χ hpN r
  exact congrArg (fun T : Module.End ℂ (cuspFormCharSpace k χ) ↦ T F) h
end HeckeRing.GL2

end
