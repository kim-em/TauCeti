/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Covolume
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Lattice
public import TauCeti.NumberTheory.ModularForms.Petersson.Discriminant
import scripts.DocRoles

set_option doc.verso true

/-!
# The discriminant and the covolume of a period lattice

For a lattice $`\Lambda \subseteq \mathbb{C}` with Weierstrass curve
$`y^2 = x^3 - (g_2 / 4) x - g_3 / 4`, the discriminant $`\Delta(\Lambda) = g_2^3 - 27 g_3^2` has
weight $`12` and the covolume weight $`-2` under homotheties: rescaling $`\Lambda` by $`c`
multiplies $`\Delta(\Lambda)` by $`c^{-12}` and $`\operatorname{covol}(\Lambda)` by $`\|c\|^2`. So

```
‖Δ(Λ)‖ covol(Λ)⁶
```

is a homothety invariant of $`\Lambda`. For $`\Lambda = \mathbb{Z} \tau + \mathbb{Z}` it is
$`(2 \pi)^{12} \|\Delta(\tau)\| (\operatorname{Im} \tau)^6`, since
$`\Delta(\mathbb{Z} \tau + \mathbb{Z}) = (2 \pi)^{12} \Delta(\tau)` for Mathlib's normalized
discriminant $`\Delta = \eta^{24}` and the covolume is $`\operatorname{Im} \tau`. Every lattice is
homothetic to $`\mathbb{Z} \tau + \mathbb{Z}` for each $`\tau` with the same $`j`-invariant, so

```
‖Δ(Λ)‖ covol(Λ)⁶ = (2 π)¹² φ(τ),    φ(τ) = ‖Δ(τ)‖ (Im τ)⁶,
```

whenever $`j(\Lambda) = j(\tau)`
({forward}`PeriodPair.norm_weierstrassCurve_Δ_mul_covolume_pow_of_j_eq`). For an elliptic curve $`E`
over $`\mathbb{C}` this reads
$`\|\Delta(E)\| \operatorname{covol}(\Lambda_E)^6 = (2 \pi)^{12} \varphi(\tau)`, with $`\Lambda_E`
the period lattice of the invariant differential of the equation $`E`
({forward}`WeierstrassCurve.norm_Δ_mul_covolume_periodLattice_pow_of_j_eq`).

This is the archimedean part of the formula for the Faltings height of an elliptic curve: the
Faltings squared norm of the invariant differential $`\omega` of $`E` at a complex embedding is the
covolume of its period lattice, and $`\varphi` ({name}`UpperHalfPlane.discriminantPeterssonMetric`)
does not depend on the choice of $`\tau`.

## Main results

* {forward}`UpperHalfPlane.norm_weierstrassCurve_Δ_periodPair_mul_covolume_pow`: for
  $`\mathbb{Z} \tau + \mathbb{Z}` the invariant is $`(2 \pi)^{12} \varphi(\tau)`.
* {forward}`PeriodPair.norm_weierstrassCurve_Δ_smul_mul_covolume_pow`: the invariant is unchanged by
  rescaling the lattice.
* {forward}`PeriodPair.norm_weierstrassCurve_Δ_mul_covolume_pow_of_j_eq`:
  $`\|\Delta(\Lambda)\| \operatorname{covol}(\Lambda)^6 = (2 \pi)^{12} \varphi(\tau)` whenever
  $`\Lambda` and $`\mathbb{Z} \tau + \mathbb{Z}` have the same $`j`-invariant.
* {forward}`WeierstrassCurve.norm_Δ_mul_covolume_periodLattice_pow_of_j_eq`: the same for an
  elliptic curve over $`\mathbb{C}` and its period lattice.

## References

* P. Deligne, _Preuve des conjectures de Tate et de Shafarevitch (d'après G. Faltings)_,
  Séminaire Bourbaki 616 (1983/84), Exemple 1.4.
* É. Gaudron, G. Rémond, _Périodes abéliennes et hauteur de Faltings_, §7.6, proof of Lemme 7.9.
* J. H. Silverman, _The Arithmetic of Elliptic Curves_, 2nd ed., Graduate Texts in Mathematics
  106, Springer, 2009, §VI.3.
-/

public section

open Real WeierstrassCurve
open scoped UpperHalfPlane

namespace UpperHalfPlane

/-- *The invariant $`\|\Delta(\Lambda)\| \operatorname{covol}(\Lambda)^6` of
$`\Lambda = \mathbb{Z} \tau + \mathbb{Z}`* is
$`(2 \pi)^{12} \|\Delta(\tau)\| (\operatorname{Im} \tau)^6`, for Mathlib's normalized discriminant
$`\Delta = \eta^{24}`. -/
theorem norm_weierstrassCurve_Δ_periodPair_mul_covolume_pow (τ : ℍ) :
    ‖τ.periodPair.weierstrassCurve.Δ‖ * ZLattice.covolume τ.periodPair.lattice ^ 6 =
      (2 * π) ^ 12 * τ.discriminantPeterssonMetric := by
  rw [weierstrassCurve_Δ_periodPair, covolume_lattice_periodPair, discriminantPeterssonMetric_def]
  simp only [Complex.norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_real, norm_eq_abs,
    abs_of_pos pi_pos]
  ring

end UpperHalfPlane

namespace PeriodPair

/-- *$`\|\Delta(\Lambda)\| \operatorname{covol}(\Lambda)^6` is a homothety invariant*: rescaling the
lattice by {lean}`c` multiplies the discriminant by $`c^{-12}` and the covolume by $`\|c\|^2`. -/
theorem norm_weierstrassCurve_Δ_smul_mul_covolume_pow (L : PeriodPair) (c : ℂˣ) :
    ‖(c • L).weierstrassCurve.Δ‖ * ZLattice.covolume (c • L).lattice ^ 6 =
      ‖L.weierstrassCurve.Δ‖ * ZLattice.covolume L.lattice ^ 6 := by
  have hc : ‖(c : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr c.ne_zero
  rw [weierstrassCurve_smul, variableChange_Δ, covolume_lattice_smul, norm_mul, norm_pow,
    Units.val_inv_eq_inv_val, norm_inv]
  field_simp

/-- *$`\|\Delta(\Lambda)\| \operatorname{covol}(\Lambda)^6`
$`= (2 \pi)^{12} \|\Delta(\tau)\| (\operatorname{Im} \tau)^6`
whenever $`j(\Lambda) = j(\tau)`*: then $`\Lambda` is homothetic to $`\mathbb{Z} \tau + \mathbb{Z}`,
and the left side is a homothety invariant. -/
theorem norm_weierstrassCurve_Δ_mul_covolume_pow_of_j_eq {L : PeriodPair} {τ : ℍ}
    (h : L.weierstrassCurve.j = TauCeti.ModularForm.j τ) :
    ‖L.weierstrassCurve.Δ‖ * ZLattice.covolume L.lattice ^ 6 =
      (2 * π) ^ 12 * τ.discriminantPeterssonMetric := by
  rw [← UpperHalfPlane.weierstrassCurve_j_periodPair, weierstrassCurve_j_eq_iff,
    homothetic_def] at h
  obtain ⟨c, hc⟩ := h
  rw [← norm_weierstrassCurve_Δ_smul_mul_covolume_pow L c, ← weierstrassCurve_eq_of_lattice_eq hc]
  simp only [← hc, UpperHalfPlane.norm_weierstrassCurve_Δ_periodPair_mul_covolume_pow]

end PeriodPair

namespace WeierstrassCurve

/-- *$`\|\Delta(E)\| \operatorname{covol}(\Lambda_E)^6`
$`= (2 \pi)^{12} \|\Delta(\tau)\| (\operatorname{Im} \tau)^6`
for a complex elliptic curve {lean}`E`* and any {lean}`τ` in the upper half-plane with
$`j(\tau) = j(E)`, where $`\Lambda_E` is the period lattice of the invariant differential of the
equation {lean}`E`. -/
theorem norm_Δ_mul_covolume_periodLattice_pow_of_j_eq (E : WeierstrassCurve ℂ) [E.IsElliptic]
    {τ : ℍ} (h : E.j = TauCeti.ModularForm.j τ) :
    ‖E.Δ‖ * ZLattice.covolume E.periodLattice ^ 6 =
      (2 * π) ^ 12 * τ.discriminantPeterssonMetric := by
  obtain ⟨L, hL⟩ := E.exists_periodPair_lattice_eq_periodLattice
  simp only [← hL]
  rw [Δ_eq_of_periodLattice_eq hL.symm, ← PeriodPair.weierstrassCurve_Δ]
  refine PeriodPair.norm_weierstrassCurve_Δ_mul_covolume_pow_of_j_eq ?_
  rw [PeriodPair.weierstrassCurve_j, ← j_eq_of_periodLattice_eq hL.symm, h]

end WeierstrassCurve
