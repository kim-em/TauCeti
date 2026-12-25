/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.QExpansion
public import TauCeti.NumberTheory.ModularForms.DirectSum
import scripts.DocRoles

set_option doc.verso true

/-!
# Injectivity of the $`q`-expansion on the graded ring of modular forms

Mathlib's {name}`ModularForm.qExpansion_injective` shows that $`\operatorname{qExpansion}(h)` is
injective on modular forms of a single weight $`k`. On the full graded ring
$`\bigoplus_{k \in \mathbb{Z}} \operatorname{ModularForm}(\Gamma, k)`, the ring homomorphism
{name}`ModularForm.qExpansionRingHom` (and $`\mathbb{C}`-algebra homomorphism
{name}`ModularForm.qExpansionAlgHom` when {forward_lean}`(Γ : Subgroup (GL (Fin 2) ℝ)).HasDetOne`)
sums the $`q`-expansions across weights.

For every $`x \in \bigoplus_{k \in \mathbb{Z}} \operatorname{ModularForm}(\Gamma, k)` and
$`\tau : \mathbb{H}`, the power series {name}`ModularForm.qExpansionRingHom` (with parameters h, hh,
hΓ) applied to x converges at {forward_lean}`Function.Periodic.qParam h τ` to the pointwise sum
{name}`ModularForm.evalDirectSum` applied to x and τ
({forward}`TauCeti.ModularForm.hasSum_qExpansionRingHom`). Combined with linear independence of
modular forms across weights ({name}`ModularForm.evalDirectSum_injective`), this proves that
{name}`ModularForm.qExpansionRingHom` and {name}`ModularForm.qExpansionAlgHom` are injective
whenever {name}`Subgroup.IsFiniteRelIndex` holds for Γ and 𝒮ℒ.

## Main results

* {forward}`TauCeti.ModularForm.hasSum_qExpansionRingHom`: the $`q`-expansion of a mixed-weight sum
  of modular forms converges at {forward_lean}`Function.Periodic.qParam h τ` to its pointwise
  evaluation on $`\mathbb{H}`.
* {forward}`TauCeti.ModularForm.qExpansionRingHom_injective`,
  {forward}`TauCeti.ModularForm.qExpansionAlgHom_injective`: $`q`-expansion is injective on the
  graded ring of modular forms when $`\Gamma` has finite-index intersection with
  $`\operatorname{SL}_2(\mathbb{Z})`.

## References

* J.-P. Serre, _A Course in Arithmetic_, Ch. VII.
* P. Deligne, _Courbes elliptiques : formulaire d'après J. Tate_, in *Modular functions of one
  variable IV*, Lecture Notes in Math. 476, Springer, 1975.
-/

public noncomputable section

open UpperHalfPlane PowerSeries ModularForm
open scoped DirectSum MatrixGroups

namespace TauCeti.ModularForm

variable {Γ : Subgroup (GL (Fin 2) ℝ)} {h : ℝ}

/-- For a mixed-weight sum {lean}`x : ⨁ k : ℤ, ModularForm Γ k`, the $`q`-expansion power series
{lean}`ModularForm.qExpansionRingHom h hh hΓ x` converges at {lean}`Function.Periodic.qParam h τ` to
the pointwise sum {lean}`evalDirectSum x τ`. -/
theorem hasSum_qExpansionRingHom [Γ.HasDetPlusMinusOne] (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods)
    (x : ⨁ k : ℤ, _root_.ModularForm Γ k) (τ : ℍ) :
    HasSum (fun m ↦ (_root_.ModularForm.qExpansionRingHom h hh hΓ x).coeff m *
        Function.Periodic.qParam h τ ^ m)
      (evalDirectSum x τ) := by
  have : Fact (IsCusp OnePoint.infty Γ) := ⟨Γ.isCusp_of_mem_strictPeriods hh hΓ⟩
  induction x using DirectSum.induction_on with
  | zero => simp
  | of k f =>
    simpa only [_root_.ModularForm.qExpansionRingHom_apply, evalDirectSum_of] using
      _root_.ModularForm.hasSum_qExpansion f hh hΓ τ
  | add x y ihx ihy =>
    simpa only [map_add, Pi.add_apply, add_mul] using ihx.add ihy

/-- *Injectivity of $`q`-expansion on the graded ring.* When {lean}`Γ` has finite-index intersection
with $`\operatorname{SL}_2(\mathbb{Z})`, the ring homomorphism
{lean}`ModularForm.qExpansionRingHom h hh hΓ` from {lean}`⨁ k : ℤ, ModularForm Γ k` to {lean}`ℂ⟦X⟧`
is injective. -/
theorem qExpansionRingHom_injective [Γ.HasDetPlusMinusOne] [Subgroup.IsFiniteRelIndex Γ 𝒮ℒ]
    (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods) :
    Function.Injective (_root_.ModularForm.qExpansionRingHom h hh hΓ) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  refine (injective_iff_map_eq_zero _).mp evalDirectSum_injective x <| funext fun τ ↦ ?_
  have hsum := hasSum_qExpansionRingHom hh hΓ x τ
  simp only [hx, map_zero, zero_mul] at hsum
  simpa using hsum.unique hasSum_zero

@[simp]
theorem qExpansionRingHom_inj [Γ.HasDetPlusMinusOne] [Subgroup.IsFiniteRelIndex Γ 𝒮ℒ]
    (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods) {x y : ⨁ k : ℤ, _root_.ModularForm Γ k} :
    _root_.ModularForm.qExpansionRingHom h hh hΓ x =
      _root_.ModularForm.qExpansionRingHom h hh hΓ y ↔ x = y :=
  (qExpansionRingHom_injective hh hΓ).eq_iff

/-- *Injectivity of $`q`-expansion on the graded $`\mathbb{C}`-algebra.* When {lean}`Γ` has
determinant one and finite-index intersection with $`\operatorname{SL}_2(\mathbb{Z})`,
{lean}`ModularForm.qExpansionAlgHom h hh hΓ` is injective. -/
theorem qExpansionAlgHom_injective [Γ.HasDetOne] [Subgroup.IsFiniteRelIndex Γ 𝒮ℒ]
    (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods) :
    Function.Injective (_root_.ModularForm.qExpansionAlgHom h hh hΓ) :=
  qExpansionRingHom_injective hh hΓ

@[simp]
theorem qExpansionAlgHom_inj [Γ.HasDetOne] [Subgroup.IsFiniteRelIndex Γ 𝒮ℒ]
    (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods) {x y : ⨁ k : ℤ, _root_.ModularForm Γ k} :
    _root_.ModularForm.qExpansionAlgHom h hh hΓ x =
      _root_.ModularForm.qExpansionAlgHom h hh hΓ y ↔ x = y :=
  (qExpansionAlgHom_injective hh hΓ).eq_iff

end TauCeti.ModularForm

end
