/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Reparam
public import TauCeti.Geometry.Symplectic.Flux.Trans
import scripts.DocRoles

set_option doc.verso true

/-!
# The flux of concatenated and reversed diffeotopies

Let $`\sigma` be a closed two-form on a manifold $`M`. The flux
$`\operatorname{Flux}(\varphi) \in H^1_{dR}(M)` of a smooth diffeotopy $`\varphi_t` whose final
diffeomorphism preserves $`\sigma` ({name}`TauCeti.Diffeotopy.flux`) depends only on the homotopy
class of $`\varphi` relative to both time ends ({name}`TauCeti.Diffeotopy.Homotopic.flux_eq`).
Combined with the path-class laws of the temporal operations of
{module}`TauCeti.Geometry.Diffeomorphism.Diffeotopy.Reparam`, this gives their flux laws:

* a reparametrization fixing both ends of the interval has the same flux
  ({forward}`TauCeti.Diffeotopy.flux_reparam`);
* the concatenation of $`\varphi` and $`\psi` has flux
  $`\operatorname{Flux}(\varphi) + \operatorname{Flux}(\psi)`
  ({forward}`TauCeti.Diffeotopy.flux_concat`), because it is homotopic to the pointwise composite
  $`\psi_t \circ \varphi_t`, whose flux is the sum by {name}`TauCeti.Diffeotopy.flux_trans`;
* the time reversal $`\varphi_{1 - t} \circ \varphi_1^{-1}` has flux
  $`-\operatorname{Flux}(\varphi)` ({forward}`TauCeti.Diffeotopy.flux_reverse`), because it is
  homotopic to the pointwise inverse $`\varphi_t^{-1}`, whose flux is the negative by
  {name}`TauCeti.Diffeotopy.flux_symm`.

As for {name}`TauCeti.Diffeotopy.flux_trans`, only the final diffeomorphisms are required to
preserve $`\sigma`, and $`\sigma` need not be nondegenerate.

## Main results

* {forward}`TauCeti.Diffeotopy.flux_reparam`: the flux is invariant under reparametrizations fixing
  both ends.
* {forward}`TauCeti.Diffeotopy.flux_concat`: the flux is additive on concatenations.
* {forward}`TauCeti.Diffeotopy.flux_reverse`: time reversal negates the flux.

## References

* Dusa McDuff and Dietmar Salamon, _Introduction to Symplectic Topology_, 3rd ed., Oxford
  University Press, 2017, Section 10.2 (the flux homomorphism).
-/

public section

noncomputable section

open scoped ContDiff Manifold

namespace TauCeti

namespace Diffeotopy

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold J ∞ M] (Φ Ψ : Diffeotopy J ∞ M) (σ : closedForms J M 2)

/-- *Reparametrization invariance of the flux.* Reparametrizing a diffeotopy by a smooth map of
the unit interval fixing both of its ends does not change the flux. -/
theorem flux_reparam {ρ : C^∞⟮𝓡∂ 1, unitInterval; 𝓡∂ 1, unitInterval⟯} (h₀ : ρ 0 = 0)
    (h₁ : ρ 1 = 1) (hΦ : Φ.final ∈ SmoothForm.diffeomorphStabilizer σ.val)
    (h : (Φ.reparam ρ).final ∈ SmoothForm.diffeomorphStabilizer σ.val) :
    (Φ.reparam ρ).flux σ h = Φ.flux σ hΦ :=
  (Φ.reparam_homotopic h₀ h₁).flux_eq σ h hΦ

/-- *The flux of a concatenation* is the sum of the fluxes: running through $`\varphi` and then
through $`\psi` after $`\varphi_1` has flux
$`\operatorname{Flux}(\varphi) + \operatorname{Flux}(\psi)`. -/
theorem flux_concat (hΦ : Φ.final ∈ SmoothForm.diffeomorphStabilizer σ.val)
    (hΨ : Ψ.final ∈ SmoothForm.diffeomorphStabilizer σ.val)
    (h : (Φ.concat Ψ le_rfl).final ∈ SmoothForm.diffeomorphStabilizer σ.val) :
    (Φ.concat Ψ le_rfl).flux σ h = Φ.flux σ hΦ + Ψ.flux σ hΨ := by
  have hhom := Φ.concat_homotopic_trans Ψ le_rfl
  have htrans : (Φ.trans Ψ).final ∈ SmoothForm.diffeomorphStabilizer σ.val := hhom.final_eq ▸ h
  rw [hhom.flux_eq σ h htrans, flux_trans Φ Ψ σ hΦ hΨ htrans, add_comm]

/-- *The flux of a time reversal* is the negated flux: $`\varphi_{1 - t} \circ \varphi_1^{-1}` has
flux $`-\operatorname{Flux}(\varphi)`. -/
theorem flux_reverse (hΦ : Φ.final ∈ SmoothForm.diffeomorphStabilizer σ.val)
    (h : Φ.reverse.final ∈ SmoothForm.diffeomorphStabilizer σ.val) :
    Φ.reverse.flux σ h = -Φ.flux σ hΦ := by
  have hhom := Φ.reverse_homotopic_symm
  have hsymm : Φ.symm.final ∈ SmoothForm.diffeomorphStabilizer σ.val := hhom.final_eq ▸ h
  rw [hhom.flux_eq σ h hsymm, flux_symm Φ σ hΦ hsymm]

end Diffeotopy

end TauCeti
