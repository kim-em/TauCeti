/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.FiberBundle.Trivial
public import TauCeti.Topology.VectorBundle.Determinant
public import TauCeti.Topology.VectorBundle.Trivialization
import scripts.DocRoles

set_option doc.verso true

/-!
# The determinant line of a trivial bundle

Let $`F` be a finite-dimensional normed space over a complete nontrivially normed field
$`\mathbb{k}`, of dimension $`r`. The determinant line
$`\det (B \times F) = \bigwedge^r (B \times F)` of the trivial bundle $`B \times F`
($`\operatorname{DetBundle}(\mathbb{k}, F, \operatorname{Trivial}(B, F))`) is the trivial line
$`B \times \mathbb{k}`: each fibre $`\bigwedge^r F` is identified with $`\mathbb{k}` by the fixed
coordinate $`\operatorname{modelCoord}(F)` of the basis $`\operatorname{finBasis}(\mathbb{k}, F)`
({forward}`TauCeti.DetBundle.trivialEquiv`), and these identifications form a homeomorphism of total
spaces $`\det (B \times F) \simeq B \times \mathbb{k}`
({forward}`TauCeti.DetBundle.trivialHomeomorph`), namely the trivialization of $`\det (B \times F)`
induced from the global trivialization $`\operatorname{trivialization}(B, F)` of $`B \times F`,
whose base set is all of $`B`.

For $`\mathbb{k} = \mathbb{C}` and $`F = \mathbb{C}^r` this is the isomorphism
$`\det(\mathbb{C}^r) \simeq \mathbb{C}` of the determinant line of a trivial complex vector bundle
determined by the fixed basis $`\operatorname{finBasis}(\mathbb{C}, F)`. It need not be the standard
determinant of the coordinate basis of $`\mathbb{C}^r`; the two differ by a nonzero scalar.

## Main definitions

* {forward}`TauCeti.DetBundle.trivialEquiv`: the identification $`\bigwedge^r F \simeq \mathbb{k}`
  of the fibres of the determinant line of the trivial bundle $`B \times F`.
* {forward}`TauCeti.DetBundle.trivialHomeomorph`: the determinant line of the trivial bundle
  $`B \times F` is the trivial line bundle $`B \times \mathbb{k}`.

## References

* J. W. Milnor, J. D. Stasheff, _Characteristic Classes_, Annals of Mathematics Studies 76,
  Princeton (1974), §14.
-/

public section

noncomputable section

open Bundle Module

namespace TauCeti

namespace DetBundle

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {B : Type*} {F : Type*} [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]

variable (𝕜 B F) in
/-- *The determinant line of a trivial bundle is trivial*, fibrewise: the fibre $`\bigwedge^r F` of
the determinant line of $`B \times F` is identified with {lean}`𝕜` by the fixed coordinate
{name}`TauCeti.DetBundle.modelCoord` of $`F`, which reads $`v_1 \land \cdots \land v_r` as the
determinant of $`(v_1, \ldots, v_r)` in the basis {lean}`Module.finBasis 𝕜 F`
({forward}`TauCeti.DetBundle.trivialEquiv_ιMulti`). -/
def trivialEquiv (x : B) : DetBundle 𝕜 F (Trivial B F) x ≃L[𝕜] Trivial B 𝕜 x :=
  (linearEquiv 𝕜 F (Trivial B F) x ≪≫ₗ modelCoord F).toContinuousLinearEquivOfIsModuleTopology

/-- The identification of the determinant line of a trivial bundle with {lean}`𝕜` reads
$`v_1 \land \cdots \land v_r` as the determinant of $`(v_1, \ldots, v_r)` in the basis
{lean}`Module.finBasis 𝕜 F`. -/
theorem trivialEquiv_ιMulti (x : B) (v : Fin (finrank 𝕜 F) → F) :
    trivialEquiv 𝕜 B F x ((linearEquiv 𝕜 F (Trivial B F) x).symm (exteriorPower.ιMulti 𝕜 _ v)) =
      (Module.finBasis 𝕜 F).det v := by
  rw [trivialEquiv, LinearEquiv.coe_toContinuousLinearEquivOfIsModuleTopology,
    LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    Module.Basis.exteriorPowerTopEquiv_apply_ιMulti]

/-- The identification of the determinant line of a trivial bundle with {lean}`𝕜` is the fixed
coordinate $`\operatorname{modelCoord}(F)` of the determinant line of the model fibre. -/
@[simp]
theorem trivialEquiv_apply (x : B) (v : DetBundle 𝕜 F (Trivial B F) x) :
    trivialEquiv 𝕜 B F x v = modelCoord F (linearEquiv 𝕜 F (Trivial B F) x v) := by
  rw [trivialEquiv, LinearEquiv.coe_toContinuousLinearEquivOfIsModuleTopology,
    LinearEquiv.trans_apply]

/-- The inverse of the identification of the determinant line of a trivial bundle with {lean}`𝕜` is
the inverse of the fixed coordinate {name}`TauCeti.DetBundle.modelCoord` of $`F`. -/
@[simp]
theorem trivialEquiv_symm_apply (x : B) (c : 𝕜) :
    (trivialEquiv 𝕜 B F x).symm c =
      (linearEquiv 𝕜 F (Trivial B F) x).symm ((modelCoord F).symm c) := by
  rw [trivialEquiv, LinearEquiv.symm_toContinuousLinearEquivOfIsModuleTopology,
    LinearEquiv.coe_toContinuousLinearEquivOfIsModuleTopology, LinearEquiv.symm_trans_apply]

variable [TopologicalSpace B]

/-- The chart coordinate of the global trivialization {lean}`Bundle.Trivial.trivialization B F` of
$`B \times F` is the fixed coordinate {name}`TauCeti.DetBundle.modelCoord` of $`F`. -/
private theorem chartCoord_trivialization (x : B)
    (hx : x ∈ (Trivial.trivialization B F).baseSet) (v : DetBundle 𝕜 F (Trivial B F) x) :
    chartCoord (Trivial.trivialization B F) hx v = trivialEquiv 𝕜 B F x v := by
  -- The global trivialization of `B × F` is the identity on each fibre.
  have h : (Trivial.trivialization B F).linearEquivAt 𝕜 x hx = LinearEquiv.refl 𝕜 F :=
    LinearEquiv.ext fun v ↦ by
      rw [Trivialization.linearEquivAt_apply]
      simp only [Trivial.trivialization_apply, LinearEquiv.refl_apply]
  rw [chartCoord_apply, h, LinearEquiv.exteriorPower_refl, LinearEquiv.refl_apply,
    trivialEquiv_apply]

variable [CompleteSpace 𝕜]

variable (𝕜 B F) in
/-- *The determinant line of a trivial bundle is trivial.* The fibrewise identifications
{name}`TauCeti.DetBundle.trivialEquiv` of $`\bigwedge^r F` with {lean}`𝕜` form a homeomorphism of
total spaces $`\det (B \times F) \simeq B \times \mathbb{k}`
({forward}`TauCeti.DetBundle.trivialHomeomorph_apply`). It is the trivialization of the determinant
line induced by the global trivialization {lean}`Bundle.Trivial.trivialization B F`. -/
def trivialHomeomorph :
    TotalSpace 𝕜 (DetBundle 𝕜 F (Trivial B F)) ≃ₜ TotalSpace 𝕜 (Trivial B 𝕜) :=
  (trivialization (𝕜 := 𝕜) (Trivial.trivialization B F)).homeomorphTrivial <| by
    rw [trivialization_baseSet, Trivial.trivialization_baseSet]

@[simp]
theorem trivialHomeomorph_apply (p : TotalSpace 𝕜 (DetBundle 𝕜 F (Trivial B F))) :
    trivialHomeomorph 𝕜 B F p = ⟨p.proj, trivialEquiv 𝕜 B F p.proj p.snd⟩ := by
  have hx : p.proj ∈ (Trivial.trivialization B F).baseSet := by
    simp only [Trivial.trivialization_baseSet, Set.mem_univ]
  rw [trivialHomeomorph, Trivialization.homeomorphTrivial_apply, trivialization_apply_mk _ hx,
    chartCoord_trivialization]

@[simp]
theorem trivialHomeomorph_symm_apply (p : TotalSpace 𝕜 (Trivial B 𝕜)) :
    (trivialHomeomorph 𝕜 B F).symm p = ⟨p.proj, (trivialEquiv 𝕜 B F p.proj).symm p.snd⟩ := by
  rw [Homeomorph.symm_apply_eq, trivialHomeomorph_apply, ContinuousLinearEquiv.apply_symm_apply]

end DetBundle

end TauCeti
