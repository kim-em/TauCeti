/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.Sugawara.Vacuum.Field
public import TauCeti.Algebra.Lie.Current.Sugawara.Vacuum.PBW
public import TauCeti.Algebra.Lie.Current.Vacuum.Center
public import TauCeti.Algebra.Lie.Current.Vacuum.Grading
public import TauCeti.Algebra.Lie.Killing.InvariantForm
import scripts.DocRoles

set_option doc.verso true

/-!
# The center of the affine vertex algebra away from the critical level

Let $`V` be the affine vertex algebra ({name}`TauCeti.CurrentAlgebra.vacuumFormalVertexAxioms`) of a
Lie algebra $`L` with nondegenerate Killing form $`\kappa_L` over a field $`K` of characteristic
zero, at the level $`\Phi = c \cdot \kappa_L` and central value $`a`. Its center
({name}`TauCeti.FormalVertexAxioms.center`) consists of the states killed by all nonnegative
products.

Away from the critical level, that is when $`1 - 2 a c \ne 0`, the center is the vacuum line
$`K \cdot |0\rangle`
({forward}`TauCeti.CurrentAlgebra.center_vacuumFormalVertexAxioms_eq_span_vacuum`). Indeed, the
coefficient $`[[1]]` of the field of the quadratic Segal--Sugawara state $`S_{-2}|0\rangle` acts by
the Segal--Sugawara mode $`S_0`, which is $`(1 - 2 a c)` times the degree operator $`L_0`. A central
state is killed by this nonnegative product, so it has degree zero, and the degree zero piece of
$`V` is the vacuum line. At the critical level the state $`S_{-2}|0\rangle` itself is central but is
not a multiple of the vacuum. So for nontrivial $`L` the center is the vacuum line exactly away from
the critical level
({forward}`TauCeti.CurrentAlgebra.center_vacuumFormalVertexAxioms_eq_span_vacuum_iff`). Over an
algebraically closed field, when the adjoint module of $`L` is irreducible (for instance for simple
$`L`), every invariant form is a multiple of the Killing form, so the dichotomy holds at every level
({forward}`TauCeti.CurrentAlgebra.center_vacuumFormalVertexAxioms_eq_span_vacuum_iff_of_isIrreducible`).

## Main results

* {forward}`TauCeti.CurrentAlgebra.center_vacuumFormalVertexAxioms_eq_span_vacuum`: away from the
  critical level, the center of the affine vertex algebra is the vacuum line.
* {forward}`TauCeti.CurrentAlgebra.center_vacuumFormalVertexAxioms_eq_span_vacuum_iff`: for
  nontrivial $`L`, the center is the vacuum line if and only if the level is not critical.
* {forward}`TauCeti.CurrentAlgebra.center_vacuumFormalVertexAxioms_eq_span_vacuum_iff_of_isIrreducible`:
  the same dichotomy at every level of a Lie algebra with irreducible adjoint module over an
  algebraically closed field.

## References

* E. Frenkel, _Langlands Correspondence for Loop Groups_, §3.3.1 and Lemma 3.3.2, for the
  identification of the vertex center with the $`L[[t]]`-invariants, and §3.1, for the Sugawara
  operators $`L_0 = -t d/dt` away from the critical level.
* E. Frenkel, D. Ben-Zvi, _Vertex Algebras and Algebraic Curves_, 2nd ed., §3.4.6 (the center of
  $`V_k(g)` is trivial for $`k \ne -h\lor`).
-/

public section

noncomputable section

namespace TauCeti.CurrentAlgebra

-- Nondegeneracy already supplies finiteness; keep this instance local to this file.
attribute [local instance] TauCeti.finite_of_isKilling

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [LieAlgebra.IsKilling K L]
  (Φ : LinearMap.BilinForm K L) (hΦ : Φ.lieInvariant L) (hΦs : Φ.IsSymm) (a : K)

/-- *Central states have degree zero away from the critical level.* For $`\Phi = c \cdot \kappa_L`
with $`1 - 2 a c \ne 0`, the degree operator $`L_0` kills every state of the center of the affine
vertex algebra. -/
theorem vacuumDegreeOperator_apply_eq_zero_of_mem_center {c : K}
    (h : Φ = c • killingForm K L) (hc : 1 - 2 * a * c ≠ 0) {v : VacuumModule Φ hΦ hΦs a}
    (hv : v ∈ (vacuumFormalVertexAxioms Φ hΦ hΦs a).center) :
    vacuumDegreeOperator Φ hΦ hΦs a v = 0 := by
  -- The coefficient `[[1]]` of the field of `S₋₂|0⟩` is `S₀`, which is `(1 - 2 a c) L₀`.
  have hS := ((vacuumFormalVertexAxioms Φ hΦ hΦs a).mem_center v).mp hv
    (sugawaraVacuum Φ hΦ hΦs a) (0 + 1) (by norm_num)
  rw [ncoeff_vacuumFormalVertexAxioms_field_sugawaraVacuum_apply_eq_limSmul] at hS
  rw [← limSmul_sugawaraVirasoro_zero h hc, sugawaraVirasoro_def,
    ModuleTower.smul_limSmul, hS, smul_zero]

/-- *The center of the affine vertex algebra away from the critical level.* For
$`\Phi = c \cdot \kappa_L` with $`1 - 2 a c \ne 0`, the center of the affine vertex algebra is the
vacuum line $`K \cdot |0\rangle`. This includes the level $`\Phi = 0` and the central value
$`a = 0`. -/
theorem center_vacuumFormalVertexAxioms_eq_span_vacuum {c : K}
    (h : Φ = c • killingForm K L) (hc : 1 - 2 * a * c ≠ 0) :
    (vacuumFormalVertexAxioms Φ hΦ hΦs a).center = K ∙ vacuum Φ hΦ hΦs a := by
  refine le_antisymm (fun v hv ↦ ?_) ?_
  · rw [← vacuumDegreePiece_zero_eq_span, vacuumDegreePiece_eq_eigenspace, Nat.cast_zero,
      Module.End.mem_eigenspace_iff, zero_smul]
    exact vacuumDegreeOperator_apply_eq_zero_of_mem_center Φ hΦ hΦs a h hc hv
  · rw [Submodule.span_le, Set.singleton_subset_iff, ← vacuumFormalVertexAxioms_vacuum]
    exact (vacuumFormalVertexAxioms Φ hΦ hΦs a).vacuum_mem_center

/-- The quadratic Segal--Sugawara state $`S_{-2}|0\rangle` lies in the center of the affine vertex
algebra if and only if the level is critical, that is $`2 a \Phi = \kappa_L`. -/
theorem sugawaraVacuum_mem_center_iff :
    sugawaraVacuum Φ hΦ hΦs a ∈ (vacuumFormalVertexAxioms Φ hΦ hΦs a).center ↔
      (2 * a) • Φ = killingForm K L :=
  (mem_center_vacuumFormalVertexAxioms_iff_forall_envelopingι_smul_eq_zero Φ hΦ hΦs a _).trans
    forall_envelopingι_smul_sugawaraVacuum_eq_zero_iff

/-- At the critical level $`2 a \Phi = \kappa_L`, the quadratic Segal--Sugawara state
$`S_{-2}|0\rangle` lies in the center of the affine vertex algebra. -/
theorem sugawaraVacuum_mem_center (h : (2 * a) • Φ = killingForm K L) :
    sugawaraVacuum Φ hΦ hΦs a ∈ (vacuumFormalVertexAxioms Φ hΦ hΦs a).center :=
  (sugawaraVacuum_mem_center_iff Φ hΦ hΦs a).mpr h

/-- At the critical level $`2 a \Phi = \kappa_L`, the center of the affine vertex algebra of a
nontrivial Lie algebra is strictly larger than the vacuum line: it contains $`S_{-2}|0\rangle`. -/
theorem center_vacuumFormalVertexAxioms_ne_span_vacuum [Nontrivial L]
    (h : (2 * a) • Φ = killingForm K L) :
    (vacuumFormalVertexAxioms Φ hΦ hΦs a).center ≠ K ∙ vacuum Φ hΦ hΦs a := fun hc ↦
  sugawaraVacuum_notMem_span_vacuum (hc ▸ sugawaraVacuum_mem_center Φ hΦ hΦs a h)

/-- *The center of the affine vertex algebra is trivial exactly away from the critical level.* For a
nontrivial Lie algebra and $`\Phi = c \cdot \kappa_L`, the center of the affine vertex algebra is
the vacuum line $`K \cdot |0\rangle` if and only if $`2 a \Phi \ne \kappa_L`. -/
theorem center_vacuumFormalVertexAxioms_eq_span_vacuum_iff [Nontrivial L] {c : K}
    (h : Φ = c • killingForm K L) :
    (vacuumFormalVertexAxioms Φ hΦ hΦs a).center = K ∙ vacuum Φ hΦ hΦs a ↔
      (2 * a) • Φ ≠ killingForm K L := by
  refine ⟨fun hc hcrit ↦ center_vacuumFormalVertexAxioms_ne_span_vacuum Φ hΦ hΦs a hcrit hc,
    fun hcrit ↦ center_vacuumFormalVertexAxioms_eq_span_vacuum Φ hΦ hΦs a h fun hc ↦ hcrit ?_⟩
  rw [h, smul_smul, ← sub_eq_zero.mp hc, one_smul]

/-- *The center of the affine vertex algebra of a simple Lie algebra.* Over an algebraically closed
field of characteristic zero, let {lean}`L` have irreducible adjoint module and nondegenerate
Killing form, for instance {lean}`L` simple. Then for every invariant symmetric form {lean}`Φ` and
central value {lean}`a`, the center of the affine vertex algebra is the vacuum line
$`K \cdot |0\rangle` if and only if the level is not critical, that is $`2 a \Phi \ne \kappa_L`. -/
theorem center_vacuumFormalVertexAxioms_eq_span_vacuum_iff_of_isIrreducible [IsAlgClosed K]
    [LieModule.IsIrreducible K L L] :
    (vacuumFormalVertexAxioms Φ hΦ hΦs a).center = K ∙ vacuum Φ hΦ hΦs a ↔
      (2 * a) • Φ ≠ killingForm K L :=
  have := LieModule.nontrivial_of_isIrreducible K L L
  center_vacuumFormalVertexAxioms_eq_span_vacuum_iff Φ hΦ hΦs a
    (LieAlgebra.exists_eq_smul_killingForm hΦ).choose_spec

end TauCeti.CurrentAlgebra
