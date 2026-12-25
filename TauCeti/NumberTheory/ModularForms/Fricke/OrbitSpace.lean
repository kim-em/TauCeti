/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
public import Mathlib.Topology.Homeomorph.Quotient
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Diamond
public import TauCeti.NumberTheory.ModularForms.Fricke.Conjugation
import TauCeti.NumberTheory.ModularForms.Fricke.Operator
import scripts.DocRoles

set_option doc.verso true

/-!
# The Fricke involution of the orbit space $`\Gamma_1(N) \backslash \mathbb{H}`

The Fricke matrix {forward_lean}`W = !![0, -1; N, 0]` acts on $`\mathbb{H}` as $`w_N z = -1 / (N z)`
({name}`TauCeti.coe_frickeGL_smul`). It conjugates the action of $`\sigma \in \Gamma_0(N)` to that
of $`W \sigma W^{-1}` ({name}`TauCeti.frickeGL_smul_smul`, both in
{module}`TauCeti.NumberTheory.ModularForms.Fricke.Operator`), which lies in $`\Gamma_1(N)` when
$`\sigma` does. So $`w_N` carries $`\Gamma_1(N)`-orbits to $`\Gamma_1(N)`-orbits
({forward}`TauCeti.frickeGL_smul_mem_orbit`) and descends to a homeomorphism of
$`\Gamma_1(N) \backslash \mathbb{H}` ({forward}`TauCeti.gamma1QuotientFricke`). It is an involution,
since $`W^2` is scalar. It inverts the diamond operators: for
$`\sigma = \begin{pmatrix} a & b \\ c & d \end{pmatrix} \in \Gamma_0(N)` the lower-right entry of
$`W \sigma W^{-1}` is $`a`, the inverse of $`d` modulo $`N`, so
$`w_N \langle d\rangle = \langle d^{-1}\rangle w_N`.

## Main definitions

* {forward}`TauCeti.gamma1QuotientFricke`: the Fricke involution of
  $`\Gamma_1(N) \backslash \mathbb{H}`.

## Main results

* {forward}`TauCeti.frickeGL_smul_mem_orbit`: the Fricke matrix carries $`\Gamma_1(N)`-orbits to
  $`\Gamma_1(N)`-orbits.
* {forward}`TauCeti.gamma1QuotientFricke_gamma1QuotientFricke`,
  {forward}`TauCeti.gamma1QuotientFricke_symm`: the Fricke involution of
  $`\Gamma_1(N) \backslash \mathbb{H}` is an involution.
* {forward}`TauCeti.gamma1QuotientFricke_smul`: it carries the diamond operator $`\langle d\rangle`
  to $`\langle d^{-1}\rangle`.

## References

* F. Diamond and J. Shurman, _A First Course in Modular Forms_, Graduate Texts in Mathematics 228,
  Springer, 2005, §5.5.
-/

public section

open MulAction UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups

namespace TauCeti

variable (N : ℕ) [NeZero N]

/-- *The Fricke matrix normalizes $`\Gamma_1(N)`* on $`\mathbb{H}`: it carries the
$`\Gamma_1(N)`-orbit of {lean}`w` into that of $`w_N w`, $`\gamma` to $`W \gamma W^{-1}`. -/
theorem frickeGL_smul_mem_orbit {z w : ℍ} (h : z ∈ orbit (Gamma1 N) w) :
    frickeGL ℝ N • z ∈ orbit (Gamma1 N) (frickeGL ℝ N • w) := by
  obtain ⟨γ, rfl⟩ := mem_orbit_iff.mp h
  refine mem_orbit_iff.mpr ⟨frickeConjGamma1 γ, ?_⟩
  rw [Subgroup.smul_def, Subgroup.smul_def, coe_frickeConjGamma1]
  exact (frickeGL_smul_smul ⟨γ, Gamma1_le_Gamma0 N γ.property⟩ w).symm

/-- *The Fricke involution of $`\Gamma_1(N) \backslash \mathbb{H}`.* The Fricke involution
$`w_N z = -1 / (N z)` of $`\mathbb{H}` normalizes $`\Gamma_1(N)`, so it descends to a homeomorphism
of $`\Gamma_1(N) \backslash \mathbb{H}` sending the orbit of $`z` to that of $`w_N z`. It is its own
inverse ({forward}`TauCeti.gamma1QuotientFricke_symm`). -/
noncomputable def gamma1QuotientFricke :
    orbitRel.Quotient (Gamma1 N) ℍ ≃ₜ orbitRel.Quotient (Gamma1 N) ℍ :=
  Homeomorph.Quotient.congr (Homeomorph.smul (frickeGL ℝ N)) fun z w ↦ by
    simp only [Homeomorph.smul_apply, orbitRel_apply]
    exact ⟨frickeGL_smul_mem_orbit N, fun h ↦ by
      simpa only [frickeGL_smul_frickeGL_smul] using frickeGL_smul_mem_orbit N h⟩

/-- The Fricke involution sends the orbit of {lean}`z` to the orbit of $`w_N z`. -/
@[simp]
theorem gamma1QuotientFricke_mk (z : ℍ) :
    gamma1QuotientFricke N ⟦z⟧ = ⟦frickeGL ℝ N • z⟧ :=
  (rfl)

/-- The Fricke involution of $`\Gamma_1(N) \backslash \mathbb{H}` is an involution. -/
@[simp]
theorem gamma1QuotientFricke_gamma1QuotientFricke (q : orbitRel.Quotient (Gamma1 N) ℍ) :
    gamma1QuotientFricke N (gamma1QuotientFricke N q) = q := by
  induction q using Quotient.inductionOn with
  | h z => rw [gamma1QuotientFricke_mk, gamma1QuotientFricke_mk, frickeGL_smul_frickeGL_smul]

/-- The Fricke involution of $`\Gamma_1(N) \backslash \mathbb{H}` is its own inverse. -/
@[simp]
theorem gamma1QuotientFricke_symm : (gamma1QuotientFricke N).symm = gamma1QuotientFricke N :=
  Homeomorph.ext fun q ↦ (gamma1QuotientFricke N).symm_apply_eq.mpr
    (gamma1QuotientFricke_gamma1QuotientFricke N q).symm

/-- *The Fricke involution inverts the diamond operators*:
$`w_N \langle d\rangle = \langle d^{-1}\rangle w_N` on $`\Gamma_1(N) \backslash \mathbb{H}`. -/
theorem gamma1QuotientFricke_smul (d : (ZMod N)ˣ) (q : orbitRel.Quotient (Gamma1 N) ℍ) :
    gamma1QuotientFricke N (d • q) = d⁻¹ • gamma1QuotientFricke N q := by
  obtain ⟨σ, rfl⟩ := Gamma0Map_toHomUnits_surjective d
  induction q using Quotient.inductionOn with
  | h z =>
    rw [units_smul_gamma1Quotient_mk, gamma1QuotientFricke_mk, gamma1QuotientFricke_mk,
      frickeGL_smul_smul, ← toHomUnits_gamma0Map_frickeConjGamma0_eq_inv,
      units_smul_gamma1Quotient_mk, coe_frickeConjGamma0]

end TauCeti
