/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Local.ZeroClass
public import TauCeti.Analysis.PDE.Vortex.Divisor.JointSmooth
public import TauCeti.Analysis.Polynomial.Monic.UniversalSection.ZeroCharge
import TauCeti.Analysis.Polynomial.Monic.OfCoeff
import scripts.DocRoles

set_option doc.verso true

/-!
# The universal plane vortex section and the universal divisor

For $`c \in \mathbb{C}^m`, the coefficients of the monic polynomial $`P_c` =
{forward_lean}`TauCeti.Polynomial.monicOfCoeff c` and so the elementary symmetric coordinates of a
point of $`\operatorname{Sym} \mathbb{C} m`, Taubes's normalized plane vortex $`y_c`
({name}`TauCeti.Vortex.normalizedVortex`) is the framed vortex with zero divisor the roots of
$`P_c`, collisions included. Its sections form the *universal vortex section*

$`\alpha(c, w) = \alpha_{y_c}(w)`

({forward}`TauCeti.Vortex.universalVortexSection`), a continuous function on
$`\mathbb{C}^m \times \mathbb{C}`, jointly smooth by
{name}`TauCeti.Vortex.contDiff_normalizedVortex_uncurry`. This file identifies its zeros, with their
multiplicities, with the universal divisor of $`\operatorname{Sym} \mathbb{C} m \times \mathbb{C}`,
the pairs $`(D, w)` with $`w` a point of $`D`.

The section of $`y_c` is $`g_c e^{u_c} P_c`, for the unitary end-normalizing gauge $`g_c`
({name}`TauCeti.Vortex.polynomialGauge`) and the real amplitude $`u_c`
({name}`TauCeti.Vortex.sectionValue_normalizedVortex`, with the nowhere vanishing factor
{name}`TauCeti.Vortex.normalizedVortexFactor`), so the universal vortex section is a nowhere
vanishing multiple of the universal section $`(c, w) \mapsto P_c(w)`
({forward}`TauCeti.Vortex.exists_universalVortexSection_eq_mul`), the canonical section of the
universal divisor ({name}`TauCeti.Polynomial.universalSection`). Hence:

* the universal vortex section vanishes exactly on the universal divisor
  ({forward}`TauCeti.Vortex.universalVortexSection_coeffEquiv_eq_zero_iff`);
* it has the same zero charge as the universal section along every disc
  ({forward}`TauCeti.Vortex.zeroCharge_universalVortexSection`), so along the round disc
  $`B(a, \rho)` of the fibre over $`c` it counts the zeros of $`y_c` in that disc with multiplicity
  ({forward}`TauCeti.Vortex.zeroCharge_universalVortexSection_eq_card_filter_roots`), and it
  vanishes with multiplicity one along the universal divisor
  ({forward}`TauCeti.Vortex.zeroCharge_universalVortexSection_eq_one`);
* it has the same zero class as the universal section
  ({forward}`TauCeti.Vortex.zeroClass_universalVortexSection`), the relative Euler class of the
  section in the cohomology of $`\mathbb{C}^m \times \mathbb{C}` relative to the complement of the
  universal divisor.

So the vortex map, which sends a vortex to its zero divisor, compares the zero divisor of the
universal vortex section with the universal divisor as weighted divisors and as classes, not only
fibre by fibre. In a family of vortices inserted along the normal planes of a curve, the
configurations of $`m` points in each normal plane are read in these coordinates, and the universal
vortex section is the local model of the section $`\alpha` whose zero divisor is the weighted
universal divisor of the family.

## Main definitions

* {forward_lean}`TauCeti.Vortex.universalVortexSection m`: the section
  $`(c, w) \mapsto \alpha_{y_c}(w)`.

## Main results

* {forward}`TauCeti.Vortex.exists_universalVortexSection_eq_mul`: it is a nowhere vanishing multiple
  of the universal section.
* {forward}`TauCeti.Vortex.zeroCharge_universalVortexSection`,
  {forward}`TauCeti.Vortex.zeroClass_universalVortexSection`: it has the zero charges and the zero
  class of the universal section.

## References

* C. H. Taubes, _Arbitrary N-vortex solutions to the first order Ginzburg–Landau equations_,
  Comm. Math. Phys. 72 (1980), 277–292.
* C. H. Taubes, _GR = SW: counting curves and connections_, J. Differential Geom. 52 (1999),
  453–609.
-/

public section

open Polynomial Metric TauCeti.Polynomial
open scoped Complex.UnitDisc

namespace TauCeti.Vortex

variable (m : ℕ)

/-- The *universal vortex section* $`(c, w) \mapsto \alpha_{y_c}(w)` on
$`\mathbb{C}^m \times \mathbb{C}`: the section of the normalized plane vortex $`y_c` with zero
divisor the roots of $`P_c = \operatorname{monicOfCoeff}(c)`, at the point $`w`. -/
noncomputable def universalVortexSection : C((Fin m → ℂ) × ℂ, ℂ) where
  toFun p := sectionValue (normalizedVortex p.1) p.2
  continuous_toFun := by
    have h := (contDiff_normalizedVortex_uncurry (m := m)).continuous
    simp only [sectionValue_apply]
    fun_prop

variable {m}

@[simp]
theorem universalVortexSection_apply (c : Fin m → ℂ) (w : ℂ) :
    universalVortexSection m (c, w) = sectionValue (normalizedVortex c) w :=
  (rfl)

/-- *The universal vortex section is a unit multiple of the universal section.* The section of
$`y_c` at $`w` is $`g_c(w) e^{u_c(w)} P_c(w)` for a unitary gauge $`g_c` and a real amplitude
$`u_c`, both continuous in $`(c, w)`. -/
theorem exists_universalVortexSection_eq_mul :
    ∃ u : C((Fin m → ℂ) × ℂ, ℂ), (∀ p, u p ≠ 0) ∧
      universalVortexSection m = u * universalSection ℂ m :=
  ⟨⟨fun p ↦ normalizedVortexFactor p.1 p.2, contDiff_normalizedVortexFactor.continuous⟩,
    fun p ↦ normalizedVortexFactor_ne_zero p.1 p.2, by
      ext ⟨c, w⟩
      simpa using sectionValue_normalizedVortex c w⟩

/-- The universal vortex section vanishes exactly where the universal section does. -/
theorem universalVortexSection_eq_zero_iff_universalSection_eq_zero (p : (Fin m → ℂ) × ℂ) :
    universalVortexSection m p = 0 ↔ universalSection ℂ m p = 0 := by
  obtain ⟨u, hu, h⟩ := exists_universalVortexSection_eq_mul (m := m)
  rw [h, mul_apply, mul_eq_zero, or_iff_right (hu _)]

/-- The universal vortex section vanishes at $`(c, w)` exactly when {lean}`w` is a root of $`P_c`.
-/
theorem universalVortexSection_eq_zero_iff {c : Fin m → ℂ} {w : ℂ} :
    universalVortexSection m (c, w) = 0 ↔ w ∈ (monicOfCoeff c).roots := by
  rw [universalVortexSection_eq_zero_iff_universalSection_eq_zero, universalSection_eq_zero_iff]

/-- *The zero set of the universal vortex section is the universal divisor.* In the elementary
symmetric chart of {lean}`Sym ℂ m`, the section of the vortex with divisor {lean}`D` vanishes at
{lean}`w` exactly when {lean}`w` is a point of {lean}`D`. -/
theorem universalVortexSection_coeffEquiv_eq_zero_iff {D : Sym ℂ m} {w : ℂ} :
    universalVortexSection m (Sym.coeffEquiv ℂ m D, w) = 0 ↔ w ∈ D := by
  rw [universalVortexSection_eq_zero_iff, ← universalSection_eq_zero_iff,
    universalSection_coeffEquiv_eq_zero_iff]

/-- *The universal vortex section has the zero charges of the universal section.* Along every disc
in $`\mathbb{C}^m \times \mathbb{C}`, the zeros of the universal vortex section and of the universal
section have the same total multiplicity. -/
theorem zeroCharge_universalVortexSection (σ : C(𝔻, (Fin m → ℂ) × ℂ)) :
    (universalVortexSection m).zeroCharge σ = (universalSection ℂ m).zeroCharge σ := by
  obtain ⟨u, hu, h⟩ := exists_universalVortexSection_eq_mul (m := m)
  rw [h, ContinuousMap.zeroCharge_mul_left _ fun z ↦ hu (σ z)]

open scoped Classical in
/-- *The zero charges of a vortex count its zeros.* The zero charge of the universal vortex section
along a round disc $`z \mapsto (c, a + \rho z)` in the fibre over {lean}`c` is the number of zeros
of the vortex $`y_c` in the disc $`B(a, \rho)`, the roots of $`P_c` there, counted with
multiplicity. -/
theorem zeroCharge_universalVortexSection_eq_card_filter_roots {σ : C(𝔻, (Fin m → ℂ) × ℂ)}
    {c : Fin m → ℂ} {a : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hσ : ∀ z : 𝔻, σ z = (c, a + ρ * z)) :
    (universalVortexSection m).zeroCharge σ =
      ((monicOfCoeff c).roots.filter (· ∈ ball a ρ)).card := by
  rw [zeroCharge_universalVortexSection, zeroCharge_universalSection_eq_card_filter_roots hρ hσ]

/-- *The universal vortex section vanishes to order one on the universal divisor.* At a zero
$`(c, w)` of the universal vortex section, $`m \ge 1`, the disc $`z \mapsto (c + \rho z e_0, w)`
moving the constant coefficient, $`\rho \ne 0`, has zero charge one. -/
theorem zeroCharge_universalVortexSection_eq_one {n : ℕ}
    {σ : C(𝔻, (Fin (n + 1) → ℂ) × ℂ)} {c : Fin (n + 1) → ℂ} {w : ℂ}
    (h : universalVortexSection (n + 1) (c, w) = 0) {ρ : ℂ} (hρ : ρ ≠ 0)
    (hσ : ∀ z : 𝔻, σ z = (c + Pi.single 0 (ρ * z), w)) :
    (universalVortexSection (n + 1)).zeroCharge σ = 1 := by
  rw [universalVortexSection_eq_zero_iff, ← universalSection_eq_zero_iff] at h
  rw [zeroCharge_universalVortexSection, zeroCharge_universalSection_eq_one h hρ hσ]

/-- *The universal vortex section has the zero class of the universal section.* Relative to the
complement of any set {lean}`Z` containing the universal divisor, the zero classes of the universal
vortex section and of the universal section in
$`H^2(\mathbb{C}^m \times \mathbb{C}, \mathbb{C}^m \times \mathbb{C} \setminus Z; \mathbb{Z})`
agree. -/
theorem zeroClass_universalVortexSection {Z : Set ((Fin m → ℂ) × ℂ)}
    (hZ : ∀ p ∉ Z, universalSection ℂ m p ≠ 0) :
    (universalVortexSection m).zeroClass (fun p hp ↦
        (universalVortexSection_eq_zero_iff_universalSection_eq_zero p).not.2 (hZ p hp)) =
      (universalSection ℂ m).zeroClass hZ := by
  obtain ⟨u, hu, h⟩ := exists_universalVortexSection_eq_mul (m := m)
  simp only [h]
  exact ContinuousMap.zeroClass_mul_left u _ hu hZ

end TauCeti.Vortex
