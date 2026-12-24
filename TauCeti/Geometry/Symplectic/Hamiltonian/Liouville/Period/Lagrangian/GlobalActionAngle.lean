/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Period.GlobalActionAngle
public import TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Period.Lagrangian.CechClass
public import TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Period.Monodromy
import scripts.DocRoles

set_option doc.verso true

/-!
# Duistermaat's criterion with the monodromy and the Lagrangian class

Let $`\sigma` be a closed symplectic form on a boundaryless manifold $`M`, let $`\pi : M \to B` be a
regular Lagrangian torus fibration
({name}`TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration`) with period lattice
$`\Lambda \subseteq T\cdot B`, and let $`p > 0` be the period of the angles. Duistermaat identified
the obstructions to action–angle coordinates on $`M`: the *linear monodromy*
$`\pi_1(B, x) \to \operatorname{GL}(\Lambda_x)` of the period lattice
({name}`TauCeti.latticeMonodromyHom`), the *exactness of the period forms*, and the *Lagrangian
class* of $`\pi` in $`H^1(B; Z^1/\Lambda)`
({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.lagrangianClass)}`IsLagrangianTorusFibration.lagrangianClass`).
This file states his criterion in these terms. All declarations are in the namespace
{name}`TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration`.

* There are action–angle coordinates on $`B \times T^n` whose actions $`a : B \to \mathbb{R}^n` form
  a local diffeomorphism exactly when the linear monodromy is trivial at every point, the period
  lattice is spanned at every point by the exact one-forms $`p \cdot da_j` for some local
  diffeomorphism $`a`, and the Lagrangian class vanishes
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.exists_actionAngle_iff_exists_periodLattice_eq_closure_and_lagrangianClass_eq_zero)}`exists_actionAngle_iff_exists_periodLattice_eq_closure_and_lagrangianClass_eq_zero`).
* Over a base of dimension $`n`, there are global action–angle coordinates, an injective symplectic
  local diffeomorphism $`M \to T\cdot T^n` with actions pulled back from $`B`, exactly when the
  linear monodromy is trivial at every point, the period lattice is spanned by the exact one-forms
  $`p \cdot da_j` for some smooth injective $`a : B \to \mathbb{R}^n`, and the Lagrangian class
  vanishes; see
  {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.exists_injective_actionAngle_iff_exists_periodLattice_eq_closure_and_lagrangianClass_eq_zero)}`exists_injective_actionAngle_iff_exists_periodLattice_eq_closure_and_lagrangianClass_eq_zero`.

The names leave out the monodromy condition, which the period condition already implies (see
below); {lit}`exists_periodLattice_eq_closure` stands for the existence of such an $`a` with exact
period forms.

Over a connected base, trivial monodromy is equivalent to a global frame
$`\alpha_1, \ldots, \alpha_n` of closed one-forms spanning the period lattice
({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.latticeMonodromyHom_eq_one_iff_exists_periodLattice_eq_closure)}`latticeMonodromyHom_eq_one_iff_exists_periodLattice_eq_closure`);
the second condition asks that such a frame can be chosen exact, $`\alpha_j = p \cdot da_j`, which
by itself forces trivial monodromy
({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.latticeMonodromyHom_eq_one_of_periodLattice_eq_closure_smul_mfderiv)}`latticeMonodromyHom_eq_one_of_periodLattice_eq_closure_smul_mfderiv`).
The proofs combine the forms of the criterion with a fixed developing map,
{name (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.exists_actionAngle_iff)}`exists_actionAngle_iff`
and
{name (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.exists_injective_actionAngle_iff)}`exists_injective_actionAngle_iff`,
in which the last condition is the existence of a smooth Lagrangian section, with the vanishing of
the Lagrangian class exactly when such a section exists
({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.exists_lagrangian_section_iff_lagrangianClass_eq_zero)}`exists_lagrangian_section_iff_lagrangianClass_eq_zero`).

Period exactness cannot be dropped: trivial monodromy and a vanishing Lagrangian class do not give
exact period forms on the standard symplectic torus
({name (scope := "TauCeti.Geometry.Symplectic.Cotangent.Bundle.LatticeQuotient.SymplecticTorus")}`TauCeti.not_exists_actionAngle_torusSymplecticForm`).
For global action–angle coordinates, injectivity of $`a` cannot be dropped either: exact period
forms over a contractible base do not give an injective developing map on the polar rectangle
({name (scope := "TauCeti.Geometry.Symplectic.Cotangent.Bundle.LatticeQuotient.PolarRectangle")}`TauCeti.not_exists_injective_actionAngle_polarRectangle`).

## Main results

All in the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration`.

* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.exists_actionAngle_iff_exists_periodLattice_eq_closure_and_lagrangianClass_eq_zero)}`exists_actionAngle_iff_exists_periodLattice_eq_closure_and_lagrangianClass_eq_zero`:
  Duistermaat's criterion for action–angle coordinates on $`B \times T^n`.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.exists_injective_actionAngle_iff_exists_periodLattice_eq_closure_and_lagrangianClass_eq_zero)}`exists_injective_actionAngle_iff_exists_periodLattice_eq_closure_and_lagrangianClass_eq_zero`:
  Duistermaat's criterion for global action–angle coordinates.

## References

* J. J. Duistermaat, _On global action-angle coordinates_, Comm. Pure Appl. Math. 33 (1980),
  687–706, Sections 1–2.
* R. Sjamaar, _Hans Duistermaat's contributions to Poisson geometry_, Bull. Braz. Math. Soc.
  (N.S.) 42 (2011), 783–803, arXiv:1110.5627, pp. 6–10 (the criterion with the Lagrangian class,
  and trivial affine monodromy as trivial linear monodromy with exact period forms).
-/

public section

noncomputable section

open Function Set
open scoped ContDiff Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration

open CotangentBundle

variable {E H M F H' B : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M] [I.Boundaryless]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} [TopologicalSpace B] [ChartedSpace H' B] [IsManifold J ∞ B]
  [T2Space B] [BoundarylessManifold J B]
  {σ : SmoothTwoForm I M} {hσ : σ.IsNondegenerate} {π : M → B}
  (h : hσ.IsLagrangianTorusFibration J π) (hσc : σ.IsClosed)
  {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ) [Fact (0 < p)]

include h in
/-- *Duistermaat's criterion for action–angle coordinates on $`B \times T^n`.* Let {lean}`σ` be
closed. There are a local diffeomorphism $`a : B \to \mathbb{R}^{\iota}` and a symplectic local
diffeomorphism $`\Phi : M \to T\cdot T^n` with actions $`a \circ \pi` which is injective on every
fibre of {lean}`π` (action–angle coordinates on $`B \times T^n`, which give a diffeomorphism
$`M \simeq B \times T^n` over {lean}`B` by
{name (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianFibration.exists_diffeomorph_prod_of_actionAngle)}`exists_diffeomorph_prod_of_actionAngle`)
exactly when

* the linear monodromy of the period lattice is trivial at every point,
* the period forms can be chosen exact: the period lattice is spanned at every point by the
  one-forms $`p \cdot da_j` of a local diffeomorphism $`a`, and
* the Lagrangian class of {lean}`π` in $`H^1(B; Z^1/\Lambda)` vanishes. -/
theorem exists_actionAngle_iff_exists_periodLattice_eq_closure_and_lagrangianClass_eq_zero :
    (∃ (a : B → ι → ℝ) (_ : IsLocalDiffeomorph J 𝓘(ℝ, ι → ℝ) ∞ a)
      (Φ : M → CotangentBundle (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle p))
      (hΦ : IsLocalDiffeomorph I ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod
        𝓘(ℝ, (ι → ℝ) →L[ℝ] ℝ)) ∞ Φ),
      (∀ b, InjOn Φ (π ⁻¹' {b})) ∧
        SmoothForm.mpullback Φ hΦ.contMDiff
            (CotangentBundle.symplecticForm (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
              (ι → AddCircle p)) = σ ∧
        ∀ y, torusActions p (Φ y) = a (π y)) ↔
      (∀ x, latticeMonodromyHom (h.isCoveringMap_latticeProj_periodLattice hσc) x = 1) ∧
      (∃ a : B → ι → ℝ, IsLocalDiffeomorph J 𝓘(ℝ, ι → ℝ) ∞ a ∧
        ∀ b, h.periodLattice hσc b = AddSubgroup.closure (range fun j ↦
          p • ((ContinuousLinearMap.proj j : (ι → ℝ) →L[ℝ] ℝ).comp
            (mfderiv J 𝓘(ℝ, ι → ℝ) a b) : F →L[ℝ] ℝ))) ∧
      h.lagrangianClass hσc = 0 := by
  rw [← h.exists_lagrangian_section_iff_lagrangianClass_eq_zero hσc]
  constructor
  · rintro ⟨a, ha, hAA⟩
    obtain ⟨hΛ, hs⟩ := (h.exists_actionAngle_iff p hσc ha).1 hAA
    exact ⟨h.latticeMonodromyHom_eq_one_of_periodLattice_eq_closure_smul_mfderiv p hσc _
      (ha.contMDiff.of_le (by simp)) hΛ, ⟨a, ha, hΛ⟩, hs⟩
  · rintro ⟨-, ⟨a, ha, hΛ⟩, hs⟩
    exact ⟨a, ha, (h.exists_actionAngle_iff p hσc ha).2 ⟨hΛ, hs⟩⟩

include h in
/-- *Duistermaat's criterion for global action–angle coordinates.* Let {lean}`σ` be closed and let
the base have dimension $`|\iota|`. There are a map $`a : B \to \mathbb{R}^{\iota}` and an injective
symplectic local diffeomorphism $`\Phi : M \to T\cdot T^n` with actions $`a \circ \pi` (global
action–angle coordinates) exactly when

* the linear monodromy of the period lattice is trivial at every point,
* the period forms can be chosen exact with an injective global action map: the period lattice is
  spanned at every point by the one-forms $`p \cdot da_j` of a smooth injective map $`a`, and
* the Lagrangian class of {lean}`π` in $`H^1(B; Z^1/\Lambda)` vanishes. -/
theorem exists_injective_actionAngle_iff_exists_periodLattice_eq_closure_and_lagrangianClass_eq_zero
    (hι : Fintype.card ι = Module.finrank ℝ F) :
    (∃ (a : B → ι → ℝ)
      (Φ : M → CotangentBundle (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle p))
      (hΦ : IsLocalDiffeomorph I ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod
        𝓘(ℝ, (ι → ℝ) →L[ℝ] ℝ)) ∞ Φ),
      Injective Φ ∧
        SmoothForm.mpullback Φ hΦ.contMDiff
            (CotangentBundle.symplecticForm (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
              (ι → AddCircle p)) = σ ∧
        ∀ y, torusActions p (Φ y) = a (π y)) ↔
      (∀ x, latticeMonodromyHom (h.isCoveringMap_latticeProj_periodLattice hσc) x = 1) ∧
      (∃ a : B → ι → ℝ, ContMDiff J 𝓘(ℝ, ι → ℝ) ∞ a ∧ Injective a ∧
        ∀ b, h.periodLattice hσc b = AddSubgroup.closure (range fun j ↦
          p • ((ContinuousLinearMap.proj j : (ι → ℝ) →L[ℝ] ℝ).comp
            (mfderiv J 𝓘(ℝ, ι → ℝ) a b) : F →L[ℝ] ℝ))) ∧
      h.lagrangianClass hσc = 0 := by
  rw [← h.exists_lagrangian_section_iff_lagrangianClass_eq_zero hσc]
  constructor
  · rintro ⟨a, hAA⟩
    obtain ⟨ha, hinj, hΛ, hs⟩ := (h.exists_injective_actionAngle_iff p hσc hι).1 hAA
    exact ⟨h.latticeMonodromyHom_eq_one_of_periodLattice_eq_closure_smul_mfderiv p hσc _
      (ha.of_le (by simp)) hΛ, ⟨a, ha, hinj, hΛ⟩, hs⟩
  · rintro ⟨-, ⟨a, ha, hinj, hΛ⟩, hs⟩
    exact ⟨a, (h.exists_injective_actionAngle_iff p hσc hι).2 ⟨ha, hinj, hΛ, hs⟩⟩

end TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration
