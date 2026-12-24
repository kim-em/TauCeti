/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DiracSystem.Scattering.Subinterval.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Checks for the scattering data of a Dirac subinterval

Write $`a_{s\to t}`, $`b_{s\to t}` for the scattering functions of the translated potential
$`q(s + \cdot)` at time $`t - s`, and $`E`, $`\tilde{E}` for the Hermite–Biehler functions of $`q`.

* *The left endpoint $`0`.* Since $`E(0) = 1` and $`\tilde{E}(0) = -i`, the subinterval formulas
  reduce to $`a_{0\to t} = e^{itz} (E + i \tilde{E}) / 2` and
  $`b_{0\to t} = e^{itz} (E - i \tilde{E}) / 2`
  ({forward}`TauCeti.Examples.DiracSubinterval.diracScatteringA_comp_add_zero`,
  {forward}`TauCeti.Examples.DiracSubinterval.diracScatteringB_comp_add_zero`).
* *Equal endpoints.* $`a_{t\to t} = 1` and $`b_{t\to t} = 0`
  ({forward}`TauCeti.Examples.DiracSubinterval.diracScatteringA_comp_add_self`,
  {forward}`TauCeti.Examples.DiracSubinterval.diracScatteringB_comp_add_self`); in the
  Hermite–Biehler form the first is $`(E \tilde{E}^{\#} - \tilde{E} E^{\#}) / (2i) = 1`, the
  determinant identity ({forward}`TauCeti.Examples.DiracSubinterval.hermiteBiehler_formula_self`).
* *The free case.* For $`q = 0`, $`a_{s\to t} = 1` and $`b_{s\to t} = 0`
  ({forward}`TauCeti.Examples.DiracSubinterval.diracScatteringA_comp_add_zero_potential`,
  {forward}`TauCeti.Examples.DiracSubinterval.diracScatteringB_comp_add_zero_potential`), and both
  sides of the subinterval Plancherel identity vanish.
-/

public section

open Complex MeasureTheory Set
open scoped ComplexConjugate

namespace TauCeti.Examples.DiracSubinterval

variable {q : ℝ → ℂ} {t : ℝ}

/-- For $`s = 0`, $`a_{0\to t} = e^{itz} (E + i \tilde{E}) / 2`. -/
theorem diracScatteringA_comp_add_zero (hq : IntegrableOn q (Icc 0 t)) (ht : 0 ≤ t) (z : ℂ) :
    diracScatteringA (fun u ↦ q (0 + u)) (t - 0) z =
      exp (I * (t * z)) * (diracHermiteBiehler q t z + I * diracHermiteBiehlerDirichlet q t z) /
        2 := by
  rw [diracScatteringA_comp_add_eq_hermiteBiehler hq ⟨le_rfl, ht⟩, diracHermiteBiehler_zero,
    diracHermiteBiehlerDirichlet_zero]
  simp only [map_neg, conj_I, neg_neg, map_one, sub_zero]
  field_simp [I_ne_zero]
  linear_combination -diracHermiteBiehlerDirichlet q t z * I_sq

/-- For $`s = 0`, $`b_{0\to t} = e^{itz} (E - i \tilde{E}) / 2`. -/
theorem diracScatteringB_comp_add_zero (hq : IntegrableOn q (Icc 0 t)) (ht : 0 ≤ t) (z : ℂ) :
    diracScatteringB (fun u ↦ q (0 + u)) (t - 0) z =
      exp (I * (t * z)) * (diracHermiteBiehler q t z - I * diracHermiteBiehlerDirichlet q t z) /
        2 := by
  rw [diracScatteringB_comp_add_eq_hermiteBiehler hq ⟨le_rfl, ht⟩, diracHermiteBiehler_zero,
    diracHermiteBiehlerDirichlet_zero]
  simp only [sub_zero]
  field_simp [I_ne_zero]
  linear_combination diracHermiteBiehlerDirichlet q t z * I_sq

/-- For equal endpoints, $`a_{t\to t} = 1`. -/
theorem diracScatteringA_comp_add_self (z : ℂ) :
    diracScatteringA (fun u ↦ q (t + u)) (t - t) z = 1 := by
  rw [sub_self, diracScatteringA_zero]

/-- For equal endpoints, $`b_{t\to t} = 0`. -/
theorem diracScatteringB_comp_add_self (z : ℂ) :
    diracScatteringB (fun u ↦ q (t + u)) (t - t) z = 0 := by
  rw [sub_self, diracScatteringB_zero]

/-- For equal endpoints the Hermite–Biehler form of $`a_{t\to t}` is
$`(E \tilde{E}^{\#} - \tilde{E} E^{\#}) / (2i) = 1`.
-/
theorem hermiteBiehler_formula_self (hq : IntegrableOn q (Icc 0 t)) (ht : 0 ≤ t) (z : ℂ) :
    exp (I * ((t - t : ℝ) * z)) *
        (diracHermiteBiehler q t z * conj (diracHermiteBiehlerDirichlet q t (conj z)) -
          diracHermiteBiehlerDirichlet q t z * conj (diracHermiteBiehler q t (conj z))) /
        (2 * I) = 1 := by
  rw [← diracScatteringA_comp_add_eq_hermiteBiehler hq ⟨ht, le_rfl⟩,
    diracScatteringA_comp_add_self]

/-- The determinant identity `E E~# - E~ E# = 2i` recovered from `a_{t→t} = 1`. -/
example (hq : IntegrableOn q (Icc 0 t)) (ht : 0 ≤ t) (z : ℂ) :
    diracHermiteBiehler q t z * conj (diracHermiteBiehlerDirichlet q t (conj z)) -
      diracHermiteBiehlerDirichlet q t z * conj (diracHermiteBiehler q t (conj z)) = 2 * I := by
  have h := hermiteBiehler_formula_self hq ht z
  simpa [div_eq_one_iff_eq (mul_ne_zero two_ne_zero I_ne_zero)] using h

/-- In the free case, $`a_{s\to t} = 1`. -/
theorem diracScatteringA_comp_add_zero_potential (s t : ℝ) (z : ℂ) :
    diracScatteringA (fun u ↦ (0 : ℝ → ℂ) (s + u)) (t - s) z = 1 :=
  diracScatteringA_zero_potential _ _

/-- In the free case, $`b_{s\to t} = 0`. -/
theorem diracScatteringB_comp_add_zero_potential (s t : ℝ) (z : ℂ) :
    diracScatteringB (fun u ↦ (0 : ℝ → ℂ) (s + u)) (t - s) z = 0 :=
  diracScatteringB_zero_potential _ _

/-- In the free case both sides of the subinterval Plancherel identity vanish. -/
example (s t : ℝ) :
    ∫ x : ℝ, Real.log ‖diracScatteringA (fun u ↦ (0 : ℝ → ℂ) (s + u)) (t - s) x‖ =
      Real.pi / 2 * ∫ r in s..t, ‖(0 : ℝ → ℂ) r‖ ^ 2 := by
  simp_rw [diracScatteringA_comp_add_zero_potential]
  simp

end TauCeti.Examples.DiracSubinterval
