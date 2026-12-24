/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Period.Lagrangian.CechClass
public import TauCeti.Geometry.Manifold.DifferentialForm.Closed.ShortExact
import scripts.DocRoles

set_option doc.verso true

/-!
# The Lagrangian class under the connecting map $`H^1(B; Z^1/\Lambda) \to H^2(B; \Lambda)`

Let $`\sigma` be a symplectic form on a boundaryless manifold $`M`, let $`\pi : M \to B` be a
regular Lagrangian torus fibration
({name}`TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration`) over a paracompact base,
with period lattice $`\Lambda_b \subseteq T^*_b B`, and let $`[t] \in H^1(B; Z^1/\Lambda)` be its
Lagrangian class
({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.lagrangianClass)}`IsLagrangianTorusFibration.lagrangianClass`),
the class of the torsor cocycle $`s_j = s_i + t_{ij}` of local Lagrangian sections. The short exact
sequence of sheaves $`0 \to \Lambda \to Z^1 \to Z^1/\Lambda \to 0`
({name}`TauCeti.formModSequence_shortExact`) has a connecting map
$`\delta : H^1(B; Z^1/\Lambda) \to H^2(B; \Lambda)`, and $`\delta[t]` is the class with coefficients
in the period lattice attached to $`\pi` through this sequence.

Over a σ-compact base, such as a Hausdorff second-countable one, the class $`\delta[t]` is exactly
the obstruction to a smooth section of $`\pi`
({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.exists_section_iff_cechCohomologyδ_lagrangianClass_eq_zero)}`IsLagrangianTorusFibration.exists_section_iff_cechCohomologyδ_lagrangianClass_eq_zero`).

* If $`\pi` has a smooth section $`s_0`, then $`\delta[t] = 0`
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.cechCohomologyδ_lagrangianClass_eq_zero_of_section)}`IsLagrangianTorusFibration.cechCohomologyδ_lagrangianClass_eq_zero_of_section`):
  the Lagrangian class is then the class $`[s_0^* \sigma]_{\Lambda}` of a closed two-form
  ({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.lagrangianClass_eq_primitiveCechClass)}`IsLagrangianTorusFibration.lagrangianClass_eq_primitiveCechClass`),
  and the connecting map kills the classes of closed two-forms
  ({name}`TauCeti.cechCohomologyδ_primitiveCechClass`).
* Conversely, over a σ-compact base, if $`\delta[t] = 0`, exactness of the long exact sequence makes
  $`[t]` the image of a class of $`H^1(B; Z^1)`, which is the class of a closed two-form $`\eta` by
  the Čech–de Rham isomorphism $`H^2_{dR}(B) \cong H^1(B; Z^1)`
  ({name}`TauCeti.deRhamCohomologyTwoEquivCech`). Then $`[t] = [\eta]_{\Lambda}`, and the torsor
  cocycle of local Lagrangian sections differs from the primitive cocycle of $`\eta` by a
  coboundary, which glues local sections into a smooth section $`s_0` with $`s_0^* \sigma = \eta`
  ({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.exists_mpullback_eq_iff_lagrangianClass_eq_primitiveCechClass)}`IsLagrangianTorusFibration.exists_mpullback_eq_iff_lagrangianClass_eq_primitiveCechClass`).

The comparison of $`\delta[t]` with the topological Chern class of $`\pi` in $`H^2(B; \Lambda)`, the
class $`-\delta[t']` of the transition cocycle $`t'` of smooth local sections in
$`\Omega^1/\Lambda`, is
{name (scope := "TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Period.Lagrangian.ChernClass")}`TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.cechCohomology_map_cechCohomologyδ_lagrangianClass_eq_neg_chernClass`
in
{module -checked}`TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Period.Lagrangian.ChernClass`.

The connecting map of Čech cohomology is available for sheaves of modules over a ring in the
universe of the space, so for these sheaves of $`\mathbb{Z}`-modules $`B` and its model space live
in {lean}`Type`.

## Main results

* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.cechCohomologyδ_lagrangianClass_eq_zero_of_section)}`IsLagrangianTorusFibration.cechCohomologyδ_lagrangianClass_eq_zero_of_section`:
  over a paracompact base, $`\delta[t] = 0` when $`\pi` has a smooth section.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.exists_section_iff_cechCohomologyδ_lagrangianClass_eq_zero)}`IsLagrangianTorusFibration.exists_section_iff_cechCohomologyδ_lagrangianClass_eq_zero`:
  over a σ-compact base, $`\pi` has a smooth section exactly when $`\delta[t] = 0`.

## References

* J. J. Duistermaat, _On global action-angle coordinates_, Comm. Pure Appl. Math. 33 (1980),
  687–706, Section 2.
* N. T. Zung, *Symplectic topology of integrable Hamiltonian systems, II: Topological
  classification*, Compositio Math. 138 (2003), 125–156, Section 2.3.
* R. Sjamaar, _Hans Duistermaat's contributions to Poisson geometry_, Bull. Braz. Math. Soc. 42
  (2011), 783–803, Section 2.
-/

public section

noncomputable section

open CategoryTheory
open scoped ContDiff Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration

variable {E H M H' : Type*} {F : Type} {B : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} [TopologicalSpace B] [ChartedSpace H' B] [IsManifold J ∞ B]
  {σ : SmoothTwoForm I M} {hσ : σ.IsNondegenerate} {π : M → B}
  [T2Space M] [BoundarylessManifold I M] [I.Boundaryless] [T2Space B] [BoundarylessManifold J B]
  [ParacompactSpace B] (h : hσ.IsLagrangianTorusFibration J π) (hσc : σ.IsClosed)

/-- *The connecting map kills the Lagrangian class of a fibration with a section.* If a regular
Lagrangian torus fibration {lean}`π` over a paracompact base has a smooth section {lean}`s₀`, the
image of its Lagrangian class under the connecting map $`H^1(B; Z^1/\Lambda) \to H^2(B; \Lambda)`
vanishes: the Lagrangian class is the class of the closed two-form $`s_0^* \sigma`. -/
theorem cechCohomologyδ_lagrangianClass_eq_zero_of_section {s₀ : B → M} (hs₀ : ∀ b, π (s₀ b) = b)
    (hs₀m : ContMDiff J I ∞ s₀) :
    (formModSequence_shortExact J (closedAtForms J 1) (h.periodLatticeFamily hσc)).cechCohomologyδ 1
      (h.lagrangianClass hσc) = 0 :=
  (h.lagrangianClass_eq_primitiveCechClass hσc hs₀ hs₀m).symm ▸
    cechCohomologyδ_primitiveCechClass J _ (hσc.mpullback s₀ hs₀m)

/-- *The connecting map detects sections.* A regular Lagrangian torus fibration {lean}`π` over a
σ-compact base, such as a Hausdorff second-countable one, has a smooth section exactly when the
image of its Lagrangian class under the connecting map $`H^1(B; Z^1/\Lambda) \to H^2(B; \Lambda)`
vanishes. By exactness of the long exact sequence of $`0 \to \Lambda \to Z^1 \to Z^1/\Lambda \to 0`,
this happens exactly when the Lagrangian class comes from $`H^1(B; Z^1) \cong H^2_{dR}(B)`, that is,
when it is the class of a closed two-form $`\eta`, and then {lean}`π` has a smooth section pulling
{lean}`σ` back to $`\eta`. The σ-compactness is that of the smooth partitions of unity behind
$`H^1(B; Z^1) \cong H^2_{dR}(B)`; it is not implied by the paracompactness of {lean}`B`, which
allows uncountably many components. Conversely, on this manifold base σ-compactness implies
paracompactness ({name}`paracompact_of_locallyCompact_sigmaCompact` with
{name}`Manifold.locallyCompact_of_finiteDimensional`), but the statement keeps
{lean}`[ParacompactSpace B]` because the connecting map in it is only defined over a paracompact
base, and local compactness of {lean}`B` is not an instance inferred from its charts. -/
theorem exists_section_iff_cechCohomologyδ_lagrangianClass_eq_zero [SigmaCompactSpace B] :
    (∃ s₀ : B → M, ContMDiff J I ∞ s₀ ∧ ∀ b, π (s₀ b) = b) ↔
      (formModSequence_shortExact J (closedAtForms J 1)
        (h.periodLatticeFamily hσc)).cechCohomologyδ 1 (h.lagrangianClass hσc) = 0 := by
  have hex := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    ((formModSequence_shortExact J (closedAtForms J 1)
      (h.periodLatticeFamily hσc)).cechCohomology_exact₃ 1)
    (h.lagrangianClass hσc)
  simp only [ShortComplex.kernelSequence_g, formModSheafMap_hom] at hex
  rw [h.exists_section_iff_exists_cechCohomology_map_eq_lagrangianClass hσc, hex]
  exact Set.mem_range.symm

end TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration
