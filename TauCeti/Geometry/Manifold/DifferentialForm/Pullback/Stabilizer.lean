/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Congr
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import scripts.DocRoles

set_option doc.verso true

/-!
# Conjugating the stabilizer of a differential form

For a smooth differential form $`\alpha` on a manifold $`M`, the smooth self-diffeomorphisms
$`\varphi` with $`\varphi^* \alpha = \alpha` form the subgroup of $`\operatorname{Diff}(M)` given by
{name}`TauCeti.SmoothForm.diffeomorphStabilizer` applied to $`\alpha`. For a symplectic form
$`\omega` this is the symplectomorphism group $`\operatorname{Symp}(M, \omega)`; for a contact form
it is the group of strict contactomorphisms, and for a volume form the group of volume-preserving
diffeomorphisms.

A diffeomorphism $`e : M \to N` with $`e^* \beta = \alpha` conjugates the stabilizer of $`\alpha`
onto that of $`\beta` ({forward}`Diffeomorph.map_diffeomorphStabilizer_diffCongr`): a
self-diffeomorphism $`\varphi` of $`M` preserves $`\alpha` exactly when
$`e \circ \varphi \circ e^{-1}` preserves $`\beta`
({forward}`Diffeomorph.diffCongr_mem_diffeomorphStabilizer_iff`). For symplectic forms, a
symplectomorphism $`(M, \alpha) \cong (N, \beta)` thus identifies $`\operatorname{Symp}(M, \alpha)`
with $`\operatorname{Symp}(N, \beta)`.

## References

* D. McDuff and D. Salamon, _Introduction to Symplectic Topology_, 3rd ed., Oxford University
  Press, 2017, Chapter 10.
-/

public section

open scoped Manifold ContDiff

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

namespace Diffeomorph

open TauCeti (SmoothForm)
open TauCeti.SmoothForm

/-- If a diffeomorphism $`e : M \to N` pulls {lean}`β` back to {lean}`α`, then a self-diffeomorphism
{lean}`φ` of {lean}`M` preserves {lean}`α` exactly when its conjugate
$`e \circ \varphi \circ e^{-1}` preserves {lean}`β`. -/
theorem diffCongr_mem_diffeomorphStabilizer_iff (e : M ≃ₘ⟮I, J⟯ N) {α : SmoothForm I M F k}
    {β : SmoothForm J N F k} (h : mpullback e e.contMDiff β = α) {φ : M ≃ₘ⟮I, I⟯ M} :
    diffCongr e φ ∈ diffeomorphStabilizer β ↔ φ ∈ diffeomorphStabilizer α := by
  refine ⟨fun hφ ↦ h ▸ mem_diffeomorphStabilizer_mpullback_of_semiconj e.contMDiff
    (fun x ↦ by simp [diffCongr_apply]) hφ, fun hφ ↦ ?_⟩
  rw [← mpullback_symm_eq_of_mpullback_eq h]
  exact mem_diffeomorphStabilizer_mpullback_of_semiconj e.symm.contMDiff
    (fun y ↦ by simp [diffCongr_apply]) hφ

/-- A diffeomorphism $`e : M \to N` pulling {lean}`β` back to {lean}`α` conjugates the stabilizer of
{lean}`α` onto the stabilizer of {lean}`β`. For symplectic forms, conjugation by a symplectomorphism
identifies the symplectomorphism groups. -/
theorem map_diffeomorphStabilizer_diffCongr (e : M ≃ₘ⟮I, J⟯ N) {α : SmoothForm I M F k}
    {β : SmoothForm J N F k} (h : mpullback e e.contMDiff β = α) :
    (diffeomorphStabilizer α).map (diffCongr e).toMonoidHom = diffeomorphStabilizer β := by
  ext ψ
  rw [Subgroup.mem_map_equiv, ← diffCongr_mem_diffeomorphStabilizer_iff e h,
    MulEquiv.apply_symm_apply]

end Diffeomorph
