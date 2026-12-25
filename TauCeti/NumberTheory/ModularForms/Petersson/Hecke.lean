/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.HeckeSlash.Diamond
public import TauCeti.NumberTheory.ModularForms.Petersson.Trace

import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import scripts.DocRoles

set_option doc.verso true

/-!
# The Petersson adjoint of the Hecke operators $`T_n` at indices prime to the level

For $`n` coprime to $`N`, the Hecke operator $`T_n` on $`S_k(\Gamma_1(N))` has Petersson adjoint
$`\langle n\rangle^{-1} T_n`:

```
⟪Tₙ f, g⟫ = ⟪f, ⟨n⟩⁻¹ (Tₙ g)⟫.
```

When the second argument has nebentypus $`\chi`, the inverse diamond acts by the scalar
$`\chi(n)^{-1}`, so the formula simplifies to
$`\langle T_n f, g\rangle = \langle f, \chi(n)^{-1} T_n g\rangle`. This is the adjoint input for the
subsequent character-space stability, normality, and simultaneous-diagonalization results.

The purely Hecke-theoretic identification of the adjugate double coset, including the commutation of
$`T_n` with $`\langle n\rangle^{-1}`, is in
{module}`TauCeti.NumberTheory.ModularForms.HeckeSlash.Diamond`. This module only applies the
Petersson trace adjunction and specializes the result to a character space.

## Main results

* {forward}`HeckeRing.GL2.peterssonInnerCosets_heckeTCuspNat_left`: the adjoint formula on
  $`S_k(\Gamma_1(N))`.
* {forward}`HeckeRing.GL2.peterssonInnerCosets_heckeTCuspNat_left_of_mem_cuspFormCharSpace`: the
  formula when the second argument has nebentypus $`\chi`.

## References

* {cite "diamondshurman2005"}[F. Diamond and J. Shurman, _A first course in modular forms_],
  Theorem 5.5.3.
* {cite "miyake1989"}[T. Miyake, _Modular forms_], Theorem 4.5.4.
-/

public section

open Matrix Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup TauCeti
open HeckeRing.GLn

open scoped MatrixGroups ModularForm

local notation "φ" => Matrix.GeneralLinearGroup.map (n := Fin 2) (algebraMap ℚ ℝ)

namespace HeckeRing.GL2

variable {N n : ℕ} [NeZero N] [NeZero n] (k : ℤ)

/-- *The Petersson adjoint of $`T_n`* (Diamond–Shurman, Theorem 5.5.3). For {lean}`n` coprime to the
level {lean}`N` and cusp forms {lean}`f`, {lean}`g` on $`\Gamma_1(N)`,

$`\langle T_n f, g\rangle = \langle f, \langle n\rangle^{-1} (T_n g)\rangle`,

for the double-coset operator $`T_n = \operatorname{heckeTCuspNat}(k, n)`, which for {lean}`n`
coprime to {lean}`N` is the classical one exactly when {lean}`n` is squarefree (see
{name}`heckeTNat`). -/
theorem peterssonInnerCosets_heckeTCuspNat_left (hn : n.Coprime N)
    (f g : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :
    CuspForm.peterssonInnerCosets (heckeTCuspNat k n f) g =
      CuspForm.peterssonInnerCosets f
        (diamondOpCusp k (ZMod.unitOfCoprime n hn)⁻¹ (heckeTCuspNat k n g)) := by
  have := isFiniteRelIndex_adjugate_natDiagGL hn
  have hdet : 0 < ((φ (natDiagGL 2 ![1, n]) : GL (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ).det := by
    have h : φ (natDiagGL 2 ![1, n]) ∈ Matrix.GLPos (Fin 2) ℝ :=
      (Matrix.GeneralLinearGroup.map_mem_glpos_iff
        (f := algebraMap ℚ ℝ) Rat.cast_strictMono.monotone).mpr
        (posDetInt_le_glpos 2 (natDiagGL_mem_posDetInt 2 ![1, n]))
    rwa [Matrix.mem_glpos] at h
  rw [TauCeti.heckeTCuspNat_eq_trace_translate,
    CuspForm.peterssonInnerCosets_trace_translate hdet Iff.rfl,
    trace_translate_adjugate_natDiagGL_eq_diamondOpCusp_heckeTCuspNat k hn]

/-- For {lean}`g` of nebentypus {lean}`χ`, the adjoint formula simplifies to
$`\langle T_n f, g\rangle = \langle f, \chi(n)^{-1} T_n g\rangle`. -/
theorem peterssonInnerCosets_heckeTCuspNat_left_of_mem_cuspFormCharSpace
    {χ : (ZMod N)ˣ →* ℂˣ} (hn : n.Coprime N) (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k)
    {g : CuspForm ((Gamma1 N).map (mapGL ℝ)) k} (hg : g ∈ cuspFormCharSpace k χ) :
    CuspForm.peterssonInnerCosets (heckeTCuspNat k n f) g =
      CuspForm.peterssonInnerCosets f
        ((χ (ZMod.unitOfCoprime n hn) : ℂ)⁻¹ • heckeTCuspNat k n g) := by
  have hcomm := DFunLike.congr_fun
    (commute_heckeTCuspNat_diamondOpCusp k n (ZMod.unitOfCoprime n hn)⁻¹).eq g
  simp only [mul_apply_eq_comp] at hcomm
  rw [peterssonInnerCosets_heckeTCuspNat_left k hn, ← hcomm,
    diamondOpCusp_apply_of_mem_cuspFormCharSpace k χ _ hg, map_smul, map_inv,
    Units.val_inv_eq_inv_val]

end HeckeRing.GL2
