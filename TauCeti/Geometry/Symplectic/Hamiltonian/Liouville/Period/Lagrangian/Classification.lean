/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.LatticeQuotient.TorusBundle.PeriodLattice
public import TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Period.Lagrangian.CechClass
import scripts.DocRoles

set_option doc.verso true

/-!
# Torus bundle models of a regular Lagrangian torus fibration

Let $`\sigma` be a symplectic form on a boundaryless manifold $`M` and let $`\pi : M \to B` be a
regular Lagrangian torus fibration
({name}`TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration`) with period lattice
$`\Lambda_{\pi}` and Lagrangian class in $`H^1(B; Z^1/\Lambda_{\pi})`
({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.lagrangianClass)}`IsLagrangianTorusFibration.lagrangianClass`).
Every closed lattice family $`\Lambda` on $`B`
({name}`TauCeti.CotangentBundle.IsClosedLatticeFamily`) has a torus bundle $`T\cdot B/\Lambda`
({name}`TauCeti.CotangentBundle.TorusBundle`), a regular Lagrangian torus fibration for the form
descended from the canonical form of $`T\cdot B`. This file determines which of these torus bundles
are models of $`\pi`, that is, symplectomorphic to $`M` over $`B`:

$`T\cdot B/\Lambda \cong M` over $`B` $`\iff` $`\Lambda = \Lambda_{\pi}` and the Lagrangian class of
$`\pi` vanishes

({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.exists_torusBundle_iff_eq_periodLatticeFamily_and_lagrangianClass_eq_zero)}`exists_torusBundle_iff_eq_periodLatticeFamily_and_lagrangianClass_eq_zero`,
in the namespace
{name (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration)}`IsLagrangianTorusFibration`).
The vanishing of the Lagrangian class identifies $`\pi` with the torus bundle of its own period
lattice
({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.exists_periodTorusBundle_iff_lagrangianClass_eq_zero)}`IsLagrangianTorusFibration.exists_periodTorusBundle_iff_lagrangianClass_eq_zero`);
the point here is that no other torus bundle can be a model. Indeed a fibrewise symplectomorphism
preserves the period lattice
({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.periodLattice_eq_of_comp_eq)}`IsLagrangianTorusFibration.periodLattice_eq_of_comp_eq`),
and the period lattice of $`T\cdot B/\Lambda` is $`\Lambda`
({name}`TauCeti.CotangentBundle.TorusBundle.periodLattice_eq`), so a model $`T\cdot B/\Lambda` of
$`\pi` has $`\Lambda = \Lambda_{\pi}`
({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.eq_periodLatticeFamily_of_torusBundle)}`IsLagrangianTorusFibration.eq_periodLatticeFamily_of_torusBundle`).

## Main results

* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.eq_periodLatticeFamily_of_torusBundle)}`IsLagrangianTorusFibration.eq_periodLatticeFamily_of_torusBundle`:
  if $`T\cdot B/\Lambda` is symplectomorphic to $`M` over $`B`, then $`\Lambda` is the period
  lattice of $`\pi`.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.exists_torusBundle_iff_eq_periodLatticeFamily_and_lagrangianClass_eq_zero)}`exists_torusBundle_iff_eq_periodLatticeFamily_and_lagrangianClass_eq_zero`,
  in the namespace
  {name (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration)}`IsLagrangianTorusFibration`:
  $`T\cdot B/\Lambda` is symplectomorphic to $`M` over $`B` exactly when $`\Lambda` is the period
  lattice of $`\pi` and the Lagrangian class of $`\pi` vanishes.

The declarations are in the namespace
{name}`TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration`.

## References

* J. J. Duistermaat, _On global action-angle coordinates_, Comm. Pure Appl. Math. 33 (1980),
  687–706, Section 2 (the period lattice $`\Lambda \subset T\cdot B`, the torus bundle
  $`T\cdot B/\Lambda` and the Lagrangian class).
* N. T. Zung, *Symplectic topology of integrable Hamiltonian systems, II: Topological
  classification*, Compositio Math. 138 (2003), 125–156, Section 2.3.
-/

public section

noncomputable section

open Function
open scoped ContDiff Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration

open CotangentBundle

variable {E H M F H' B : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} [J.Boundaryless] [TopologicalSpace B] [ChartedSpace H' B]
  [IsManifold J ∞ B] [T2Space B]
  {σ : SmoothTwoForm I M} {hσ : σ.IsNondegenerate} {π : M → B}
  (h : hσ.IsLagrangianTorusFibration J π) (hσc : σ.IsClosed)
  {ι : Type*} [Finite ι] {Λ : ∀ b : B, AddSubgroup (TangentSpace J b →L[ℝ] ℝ)}
  (hΛ : IsSmoothLatticeFamily ι Λ) (hc : IsClosedLatticeFamily ι Λ)

/-- *A torus bundle model of {lean}`π` is the torus bundle of its period lattice.* If a
diffeomorphism $`T\cdot B/\Lambda \simeq M` over {lean}`B` pulls {lean}`σ` back to the symplectic
form of $`T\cdot B/\Lambda`, then {lean}`Λ` is the period lattice of {lean}`π`: a fibrewise
symplectomorphism preserves period lattices, and the period lattice of $`T\cdot B/\Lambda` is
{lean}`Λ`. -/
theorem eq_periodLatticeFamily_of_torusBundle
    {Ψ : TorusBundle Λ hΛ ≃ₘ⟮J.prod 𝓘(ℝ, F →L[ℝ] ℝ), I⟯ M}
    (hΨπ : ∀ y, π (Ψ y) = TorusBundle.proj hΛ y)
    (hΨσ : SmoothForm.mpullback Ψ Ψ.contMDiff σ = TorusBundle.symplecticForm hΛ hc) (b : B) :
    Λ b = h.periodLatticeFamily hσc b :=
  (TorusBundle.periodLattice_eq hΛ hc b).symm.trans
    ((TorusBundle.isLagrangianTorusFibration_proj hΛ hc).periodLattice_eq_of_diffeomorph
      (TorusBundle.isSymplectic_symplecticForm hΛ hc).isClosed hσc Ψ hΨσ (funext hΨπ) h b).symm

/-- *The torus bundle models of a regular Lagrangian torus fibration.* For a closed lattice family
{lean}`Λ` on {lean}`B`, there is a diffeomorphism $`T\cdot B/\Lambda \simeq M` over {lean}`B`
pulling {lean}`σ` back to the symplectic form of $`T\cdot B/\Lambda` exactly when {lean}`Λ` is the
period lattice of {lean}`π` and the Lagrangian class of {lean}`π` in $`H^1(B; Z^1/\Lambda_{\pi})`
vanishes. -/
theorem exists_torusBundle_iff_eq_periodLatticeFamily_and_lagrangianClass_eq_zero :
    (∃ Ψ : TorusBundle Λ hΛ ≃ₘ⟮J.prod 𝓘(ℝ, F →L[ℝ] ℝ), I⟯ M,
        (∀ y, π (Ψ y) = TorusBundle.proj hΛ y) ∧
          SmoothForm.mpullback Ψ Ψ.contMDiff σ = TorusBundle.symplecticForm hΛ hc) ↔
      (∀ b, Λ b = h.periodLatticeFamily hσc b) ∧ h.lagrangianClass hσc = 0 := by
  rw [← h.exists_isLagrangianMap_iff_lagrangianClass_eq_zero hσc]
  refine ⟨fun ⟨Ψ, hΨπ, hΨσ⟩ ↦ ?_, fun ⟨hΛπ, s, hsm, hs, hL⟩ ↦ ?_⟩
  · have hΛπ := h.eq_periodLatticeFamily_of_torusBundle hσc hΛ hc hΨπ hΨσ
    obtain ⟨s, hsm, hs, hsσ⟩ :=
      (h.exists_lagrangian_section_iff_torusBundle hσc hΛ hΛπ hc).2 ⟨Ψ, hΨπ, hΨσ⟩
    exact ⟨hΛπ, s, hsm, hs, (h.isLagrangianMap_iff_mpullback_eq_zero hs hsm).2 hsσ⟩
  · exact (h.exists_lagrangian_section_iff_torusBundle hσc hΛ hΛπ hc).1
      ⟨s, hsm, hs, (h.isLagrangianMap_iff_mpullback_eq_zero hs hsm).1 hL⟩

end TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration
