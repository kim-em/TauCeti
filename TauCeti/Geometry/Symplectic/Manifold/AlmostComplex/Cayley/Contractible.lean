/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Contractible
public import TauCeti.Geometry.Symplectic.Cayley.Contractible
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Cayley.Topology
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Polar
public import TauCeti.Topology.UnitInterval
import TauCeti.Topology.Homotopy.DeformationRetract
import TauCeti.Topology.Homotopy.Homotopic.Rel
import scripts.DocRoles

set_option doc.verso true

/-!
# The spaces of tame and compatible almost complex structures are contractible

Let $`\sigma` be a nondegenerate smooth two-form on a manifold $`M` with finite-dimensional model,
and let $`J_0` be a $`C^n` almost complex structure compatible with $`\sigma`. The Cayley chart at
$`J_0` ({name}`TauCeti.ContMDiffAlmostComplexStructure.tameCayleyEquiv`) identifies the $`C^n`
almost complex structures tamed by $`\sigma` with the $`C^n` sections $`\eta` of
$`\operatorname{End}(TM)` whose value at every point lies in the Cayley ball of $`\sigma` at $`J_0`,
and it is a homeomorphism for the $`C^n` topologies of any covering frame system of
$`\operatorname{End}(TM)`
({name}`TauCeti.ContMDiffAlmostComplexStructure.isHomeomorph_tameCayleyEquiv_frameTopology`). The
Cayley balls are balanced ({name}`TauCeti.SymplecticForm.Tames.balanced_cayleyBall`), so multiplying
the coordinate $`\eta` of $`J` by $`1 - t` stays in the chart. Since scalar multiplication of
sections is continuous for the $`C^n` topology, this is a homotopy from the identity of the space of
$`\sigma`-tame $`C^n` structures to the constant map at $`J_0`, which keeps $`J_0` fixed at all
times ({forward}`TauCeti.ContMDiffAlmostComplexStructure.tameCayleyContraction`). At every point it
scales the linear Cayley coordinate of the induced complex structure on the tangent space, as the
linear contraction {name}`TauCeti.SymplecticForm.Compatible.cayleyContraction` does. The compatible
Cayley balls are balanced too, so the deformation keeps $`\sigma`-compatible structures compatible,
and restricts to a contraction of the space of $`\sigma`-compatible $`C^n` structures onto $`J_0`
({forward}`TauCeti.ContMDiffAlmostComplexStructure.compatibleCayleyContraction`).

On a Hausdorff σ-compact manifold a compatible $`C^n` structure exists for every regularity $`n`
({name}`TauCeti.SmoothTwoForm.IsNondegenerate.exists_compatible_contMDiff`), so the spaces of
$`\sigma`-tame and of $`\sigma`-compatible $`C^n` almost complex structures are contractible. The
identification {name}`TauCeti.ContMDiffAlmostComplexStructure.smoothEquiv` of smooth structures with
those of regularity $`\infty` is a homeomorphism on the structures satisfying any pointwise
condition ({name}`TauCeti.SmoothAlmostComplexStructure.toContMDiffSubtypeHomeomorph`). Transporting
the contractions through it gives contractions of the spaces of $`\sigma`-tame and of
$`\sigma`-compatible smooth almost complex structures onto a smooth $`\sigma`-compatible $`J_0`, for
the $`C^{\infty}` topology of compact convergence of all derivatives, so these spaces are
contractible too.

## Main definitions

* {forward}`TauCeti.ContMDiffAlmostComplexStructure.tameCayleyContraction`: for a
  $`\sigma`-compatible $`J_0`, the deformation of the $`\sigma`-tame $`C^n` structures onto $`J_0`,
  as a homotopy relative to $`\{J_0\}`.
* {forward}`TauCeti.ContMDiffAlmostComplexStructure.compatibleCayleyContraction`: its restriction to
  the $`\sigma`-compatible $`C^n` structures.
* {name}`TauCeti.SmoothAlmostComplexStructure.toContMDiffSubtypeHomeomorph`: for the $`C^{\infty}`
  topologies, viewing smooth structures as structures of regularity $`\infty` is a homeomorphism on
  the structures satisfying any pointwise condition.
* {forward}`TauCeti.SmoothAlmostComplexStructure.tameCayleyContraction`,
  {forward}`TauCeti.SmoothAlmostComplexStructure.compatibleCayleyContraction`: for a smooth
  $`\sigma`-compatible $`J_0`, the deformations of the $`\sigma`-tame and of the
  $`\sigma`-compatible smooth structures onto $`J_0`, as homotopies relative to $`\{J_0\}`.

## Main results

* {forward}`TauCeti.ContMDiffAlmostComplexStructure.cayleyCoord_tameCayleyContraction`: at time $`t`
  the deformation multiplies the Cayley coordinate at $`J_0` by $`1 - t`.
* {forward}`TauCeti.ContMDiffAlmostComplexStructure.cayley_almostComplexStructureAt_tameCayleyContraction`:
  so it multiplies the linear Cayley coordinate at every point by $`1 - t`.
* {forward}`TauCeti.ContMDiffAlmostComplexStructure.almostComplexStructureAt_tameCayleyContraction`:
  at every point it is the linear contraction
  {name}`TauCeti.SymplecticForm.Compatible.cayleyContraction`.
* {forward}`TauCeti.ContMDiffAlmostComplexStructure.compatible_tameCayleyContraction`: it keeps
  compatible structures compatible.
* {forward}`TauCeti.ContMDiffAlmostComplexStructure.contractibleSpace_tames_frameTopology`,
  {forward}`TauCeti.ContMDiffAlmostComplexStructure.contractibleSpace_compatible_frameTopology`: on
  a Hausdorff σ-compact manifold the spaces of $`\sigma`-tame and of $`\sigma`-compatible $`C^n`
  almost complex structures are contractible.
* {forward}`TauCeti.SmoothAlmostComplexStructure.toContMDiff_tameCayleyContraction`: at regularity
  $`\top` the smooth deformation is the $`C^n` one for $`n = \top`.
* {forward}`TauCeti.SmoothAlmostComplexStructure.cayley_almostComplexStructureAt_tameCayleyContraction`,
  {forward}`TauCeti.SmoothAlmostComplexStructure.compatible_tameCayleyContraction`: the smooth
  deformation multiplies the linear Cayley coordinate at every point by $`1 - t`, and keeps
  compatible structures compatible.
* {forward}`TauCeti.SmoothAlmostComplexStructure.almostComplexStructureAt_tameCayleyContraction`: at
  every point the smooth deformation is the linear contraction too.
* {forward}`TauCeti.SmoothAlmostComplexStructure.contractibleSpace_tames_frameTopology`,
  {forward}`TauCeti.SmoothAlmostComplexStructure.contractibleSpace_compatible_frameTopology`: so are
  the spaces of $`\sigma`-tame and of $`\sigma`-compatible smooth almost complex structures.

## References

* D. McDuff and D. Salamon, _Introduction to Symplectic Topology_, third edition, Section 4.1
  (the spaces of tame and of compatible almost complex structures on a symplectic manifold are
  contractible).
* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., Section 3.2
  (the spaces of almost complex structures of finite regularity).
-/

public noncomputable section

open Bundle Set TopologicalSpace
open scoped Manifold ContDiff

namespace TauCeti

namespace ContMDiffAlmostComplexStructure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ∞}
  {ι : Type*}
  (e : ι → Trivialization (E →L[ℝ] E)
    (π (E →L[ℝ] E) (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)))
  [∀ i, MemTrivializationAtlas (e i)]
  (U : ι → Opens M) (hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet)
  {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate) {J₀ : ContMDiffAlmostComplexStructure I n M}

omit [FiniteDimensional ℝ E] in
/-- Multiplying a section with values in the Cayley balls of {lean}`σ` at {lean}`J₀` by a scalar of
absolute value at most one keeps its values in the Cayley balls. -/
theorem smul_mem_cayleyBall
    (h₀ : ∀ x, (hσ.symplecticFormAt x).Tames (J₀.almostComplexStructureAt x))
    {η : ContMDiffSection I (E →L[ℝ] E) n fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x}
    (hη : ∀ x, (η x).toLinearMap ∈
      (hσ.symplecticFormAt x).cayleyBall (J₀.almostComplexStructureAt x))
    {s : ℝ} (hs : |s| ≤ 1) (x : M) :
    ((s • η) x).toLinearMap ∈
      (hσ.symplecticFormAt x).cayleyBall (J₀.almostComplexStructureAt x) := by
  rw [ContMDiffSection.coe_smul, Pi.smul_apply, ContinuousLinearMap.toLinearMap_smul]
  exact (h₀ x).balanced_cayleyBall.smul_mem (by rwa [Real.norm_eq_abs]) (hη x)

variable (J₀) in
/-- *The Cayley contraction of tame almost complex structures.* Let {lean}`J₀` be a $`C^n` almost
complex structure compatible with a nondegenerate two-form {lean}`σ`. At time $`t` the deformation
sends a {lean}`σ`-tame $`C^n` structure $`J` to the {lean}`σ`-tame $`C^n` structure whose Cayley
coordinate at {lean}`J₀` is $`1 - t` times that of $`J`. For the $`C^n` topology of a covering frame
system of $`\operatorname{End}(TM)`, it is a homotopy from the identity to the constant map at
{lean}`J₀` which fixes {lean}`J₀`. -/
def tameCayleyContraction (hcover : ∀ x, ∃ i, x ∈ U i)
    (h₀ : ∀ x, (hσ.symplecticFormAt x).Compatible (J₀.almostComplexStructureAt x)) :
    let _ := frameTopology (n := n) e U hU
    ContinuousMap.HomotopyRel
      (ContinuousMap.id {J : ContMDiffAlmostComplexStructure I n M //
        ∀ x, (hσ.symplecticFormAt x).Tames (J.almostComplexStructureAt x)})
      (ContinuousMap.const _ ⟨J₀, fun x ↦ (h₀ x).tames⟩) {⟨J₀, fun x ↦ (h₀ x).tames⟩} :=
  let _ := ContMDiffSection.frameTopology (I := I) (n := n) e U hU
  let _ := frameTopology (n := n) e U hU
  haveI := ContMDiffSection.continuousSMul_frameTopology (I := I) (n := n) e U hU
  let Φ := J₀.tameCayleyEquiv hσ h₀
  have hΦ : IsHomeomorph Φ := isHomeomorph_tameCayleyEquiv_frameTopology e U hU hσ hcover J₀ h₀
  have hΦ₀ : (Φ.symm ⟨J₀, fun x ↦ (h₀ x).tames⟩ : ContMDiffSection I (E →L[ℝ] E) n
      fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) = 0 :=
    (coe_tameCayleyEquiv_symm_apply hσ h₀ _).trans (cayleyCoord_self _)
  { toFun := fun p ↦ Φ ⟨(unitInterval.symm p.1 : ℝ) • (Φ.symm p.2 : ContMDiffSection I
        (E →L[ℝ] E) n fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x),
      smul_mem_cayleyBall hσ (fun x ↦ (h₀ x).tames) (Φ.symm p.2).property
        (unitInterval.abs_coe_le_one _)⟩
    continuous_toFun := hΦ.continuous.comp <| Continuous.subtype_mk
      ((continuous_subtypeVal.comp (unitInterval.continuous_symm.comp continuous_fst)).smul
        (continuous_subtypeVal.comp
          (((Equiv.isHomeomorph_symm_iff Φ).2 hΦ).continuous.comp continuous_snd))) _
    map_zero_left J := (Φ.eq_symm_apply).1 (Subtype.ext (by simp))
    map_one_left J := (Φ.eq_symm_apply).1 (Subtype.ext (by
      dsimp only [ContinuousMap.const_apply]
      rw [unitInterval.symm_one, Set.Icc.coe_zero, hΦ₀]
      exact ContMDiffSection.ext fun x ↦ by simp))
    prop' t J hJ := by
      rw [Set.mem_singleton_iff] at hJ
      subst hJ
      exact (Φ.eq_symm_apply).1 (Subtype.ext (by
        dsimp only [ContinuousMap.id_apply]
        rw [hΦ₀]
        exact ContMDiffSection.ext fun x ↦ by simp)) }

/-- At time {lean}`t` the deformation {name}`tameCayleyContraction` sends {lean}`J` to the image
under the Cayley chart at {lean}`J₀` of $`1 - t` times the Cayley coordinate of {lean}`J`. -/
theorem tameCayleyContraction_apply (hcover : ∀ x, ∃ i, x ∈ U i)
    (h₀ : ∀ x, (hσ.symplecticFormAt x).Compatible (J₀.almostComplexStructureAt x))
    (t : unitInterval)
    (J : {J : ContMDiffAlmostComplexStructure I n M //
      ∀ x, (hσ.symplecticFormAt x).Tames (J.almostComplexStructureAt x)}) :
    let _ := frameTopology (n := n) e U hU
    tameCayleyContraction e U hU hσ J₀ hcover h₀ (t, J) =
      J₀.tameCayleyEquiv hσ h₀ ⟨(unitInterval.symm t : ℝ) • ((J₀.tameCayleyEquiv hσ h₀).symm J :
        ContMDiffSection I (E →L[ℝ] E) n fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x),
        smul_mem_cayleyBall hσ (fun x ↦ (h₀ x).tames)
          ((J₀.tameCayleyEquiv hσ h₀).symm J).property (unitInterval.abs_coe_le_one _)⟩ :=
  (rfl)

/-- *The Cayley contraction scales the Cayley coordinate.* At time {lean}`t` the deformation
{name}`tameCayleyContraction` multiplies the Cayley coordinate at {lean}`J₀` by $`1 - t`. -/
@[simp]
theorem cayleyCoord_tameCayleyContraction (hcover : ∀ x, ∃ i, x ∈ U i)
    (h₀ : ∀ x, (hσ.symplecticFormAt x).Compatible (J₀.almostComplexStructureAt x))
    (t : unitInterval)
    (J : {J : ContMDiffAlmostComplexStructure I n M //
      ∀ x, (hσ.symplecticFormAt x).Tames (J.almostComplexStructureAt x)}) :
    let _ := frameTopology (n := n) e U hU
    J₀.cayleyCoord (tameCayleyContraction e U hU hσ J₀ hcover h₀ (t, J)).val
        (fun x ↦ isUnit_add_of_tames hσ (h₀ x).tames
          ((tameCayleyContraction e U hU hσ J₀ hcover h₀ (t, J)).property x)) =
      (unitInterval.symm t : ℝ) •
        J₀.cayleyCoord J fun x ↦ isUnit_add_of_tames hσ (h₀ x).tames (J.property x) := by
  intro _
  rw [← coe_tameCayleyEquiv_symm_apply hσ h₀, ← coe_tameCayleyEquiv_symm_apply hσ h₀,
    tameCayleyContraction_apply, Equiv.symm_apply_apply]

/-- *The Cayley contraction at every point.* At every point {lean}`x`, the structure
{name}`tameCayleyContraction` assigns to {lean}`J` at time {lean}`t` has linear Cayley coordinate at
{lean}`J₀` equal to $`1 - t` times that of {lean}`J`, as for the linear contraction
{name}`TauCeti.SymplecticForm.Compatible.cayleyContraction` of the tame complex structures on the
tangent space. -/
@[simp]
theorem cayley_almostComplexStructureAt_tameCayleyContraction (hcover : ∀ x, ∃ i, x ∈ U i)
    (h₀ : ∀ x, (hσ.symplecticFormAt x).Compatible (J₀.almostComplexStructureAt x))
    (t : unitInterval)
    (J : {J : ContMDiffAlmostComplexStructure I n M //
      ∀ x, (hσ.symplecticFormAt x).Tames (J.almostComplexStructureAt x)}) (x : M) :
    let _ := frameTopology (n := n) e U hU
    (J₀.almostComplexStructureAt x).cayley
        ((tameCayleyContraction e U hU hσ J₀ hcover h₀ (t, J)).val.almostComplexStructureAt x) =
      (unitInterval.symm t : ℝ) •
        (J₀.almostComplexStructureAt x).cayley (J.val.almostComplexStructureAt x) := by
  intro _
  have h := congrArg (fun η ↦ (η x).toLinearMap)
    (cayleyCoord_tameCayleyContraction e U hU hσ hcover h₀ t J)
  simpa [cayley_almostComplexStructureAt, cayleyCoord_apply,
    -cayleyCoord_tameCayleyContraction] using h

/-- *The Cayley contraction is the linear Cayley contraction at every point.* At every point
{lean}`x`, the structure {name}`tameCayleyContraction` assigns to {lean}`J` at time {lean}`t`
induces on the tangent space the complex structure that the linear contraction
{name}`TauCeti.SymplecticForm.Compatible.cayleyContraction` onto {lean}`J₀ x` assigns to
{lean}`J.val x` at time {lean}`t`. -/
theorem almostComplexStructureAt_tameCayleyContraction (hcover : ∀ x, ∃ i, x ∈ U i)
    (h₀ : ∀ x, (hσ.symplecticFormAt x).Compatible (J₀.almostComplexStructureAt x))
    (t : unitInterval)
    (J : {J : ContMDiffAlmostComplexStructure I n M //
      ∀ x, (hσ.symplecticFormAt x).Tames (J.almostComplexStructureAt x)}) (x : M) :
    let _ := frameTopology (n := n) e U hU
    (tameCayleyContraction e U hU hσ J₀ hcover h₀ (t, J)).val.almostComplexStructureAt x =
      (SymplecticForm.Compatible.cayleyContraction (V := E) (h₀ x)
        (t, ⟨J.val.almostComplexStructureAt x, J.property x⟩)).val := by
  intro _
  refine (h₀ x).eq_of_cayley_eq ((tameCayleyContraction e U hU hσ J₀ hcover h₀ (t, J)).property x)
    (SymplecticForm.Compatible.cayleyContraction (V := E) (h₀ x) _).property ?_
  rw [cayley_almostComplexStructureAt_tameCayleyContraction]
  exact (SymplecticForm.Compatible.cayley_cayleyContraction (V := E) (h₀ x) t
    ⟨J.val.almostComplexStructureAt x, J.property x⟩).symm

/-- *The Cayley contraction keeps compatible structures compatible.* If {lean}`J` is compatible with
{lean}`σ`, so is the structure {name}`tameCayleyContraction` assigns to it at every time. -/
theorem compatible_tameCayleyContraction (hcover : ∀ x, ∃ i, x ∈ U i)
    (h₀ : ∀ x, (hσ.symplecticFormAt x).Compatible (J₀.almostComplexStructureAt x))
    (t : unitInterval)
    {J : {J : ContMDiffAlmostComplexStructure I n M //
      ∀ x, (hσ.symplecticFormAt x).Tames (J.almostComplexStructureAt x)}}
    (hJ : ∀ x, (hσ.symplecticFormAt x).Compatible (J.val.almostComplexStructureAt x)) (x : M) :
    let _ := frameTopology (n := n) e U hU
    (hσ.symplecticFormAt x).Compatible
      ((tameCayleyContraction e U hU hσ J₀ hcover h₀ (t, J)).val.almostComplexStructureAt x) := by
  intro _
  rw [← (h₀ x).cayley_mem_compatibleCayleyBall_iff
      ((tameCayleyContraction e U hU hσ J₀ hcover h₀ (t, J)).property x),
    cayley_almostComplexStructureAt_tameCayleyContraction]
  exact (h₀ x).smul_cayley_mem_compatibleCayleyBall (hJ x) (unitInterval.abs_coe_le_one _)

variable (J₀) in
/-- *The Cayley contraction of compatible almost complex structures.* Let {lean}`J₀` be a $`C^n`
almost complex structure compatible with a nondegenerate two-form {lean}`σ`. The restriction of
{name}`tameCayleyContraction` to the {lean}`σ`-compatible $`C^n` structures is, for the $`C^n`
topology of a covering frame system of $`\operatorname{End}(TM)`, a homotopy from the identity to
the constant map at {lean}`J₀` which fixes {lean}`J₀`. -/
def compatibleCayleyContraction (hcover : ∀ x, ∃ i, x ∈ U i)
    (h₀ : ∀ x, (hσ.symplecticFormAt x).Compatible (J₀.almostComplexStructureAt x)) :
    let _ := frameTopology (n := n) e U hU
    ContinuousMap.HomotopyRel
      (ContinuousMap.id {J : ContMDiffAlmostComplexStructure I n M //
        ∀ x, (hσ.symplecticFormAt x).Compatible (J.almostComplexStructureAt x)})
      (ContinuousMap.const _ ⟨J₀, h₀⟩) {⟨J₀, h₀⟩} :=
  let _ := frameTopology (n := n) e U hU
  (tameCayleyContraction e U hU hσ J₀ hcover h₀).restrictSubtype (fun _ hJ x ↦ (hJ x).tames) h₀
    fun t _ hJ ↦ compatible_tameCayleyContraction e U hU hσ hcover h₀ t hJ

/-- The deformation {name}`compatibleCayleyContraction` is {name}`tameCayleyContraction` on the
compatible structures. -/
@[simp]
theorem coe_compatibleCayleyContraction_apply (hcover : ∀ x, ∃ i, x ∈ U i)
    (h₀ : ∀ x, (hσ.symplecticFormAt x).Compatible (J₀.almostComplexStructureAt x))
    (t : unitInterval)
    (J : {J : ContMDiffAlmostComplexStructure I n M //
      ∀ x, (hσ.symplecticFormAt x).Compatible (J.almostComplexStructureAt x)}) :
    let _ := frameTopology (n := n) e U hU
    (compatibleCayleyContraction e U hU hσ J₀ hcover h₀ (t, J) :
        ContMDiffAlmostComplexStructure I n M) =
      tameCayleyContraction e U hU hσ J₀ hcover h₀ (t, ⟨J, fun x ↦ (J.property x).tames⟩) := by
  intro _
  exact ContinuousMap.HomotopyRel.coe_restrictSubtype_apply ..

/-- *The tame almost complex structures form a contractible space.* On a Hausdorff σ-compact
manifold with finite-dimensional model, the $`C^n` almost complex structures tamed by a
nondegenerate two-form {lean}`σ` form a contractible space for the $`C^n` topology of any covering
frame system of $`\operatorname{End}(TM)`. -/
theorem contractibleSpace_tames_frameTopology [T2Space M] [SigmaCompactSpace M]
    (hcover : ∀ x, ∃ i, x ∈ U i) :
    let _ := frameTopology (n := n) e U hU
    ContractibleSpace {J : ContMDiffAlmostComplexStructure I n M //
      ∀ x, (hσ.symplecticFormAt x).Tames (J.almostComplexStructureAt x)} := by
  intro _
  obtain ⟨J₀, h₀⟩ := hσ.exists_compatible_contMDiff (n := n)
  exact (contractible_iff_id_nullhomotopic _).2 ⟨⟨J₀, fun x ↦ (h₀ x).tames⟩,
    ⟨(tameCayleyContraction e U hU hσ J₀ hcover h₀).toHomotopy⟩⟩

/-- *The compatible almost complex structures form a contractible space.* On a Hausdorff σ-compact
manifold with finite-dimensional model, the $`C^n` almost complex structures compatible with a
nondegenerate two-form {lean}`σ` form a contractible space for the $`C^n` topology of any covering
frame system of $`\operatorname{End}(TM)`. -/
theorem contractibleSpace_compatible_frameTopology [T2Space M] [SigmaCompactSpace M]
    (hcover : ∀ x, ∃ i, x ∈ U i) :
    let _ := frameTopology (n := n) e U hU
    ContractibleSpace {J : ContMDiffAlmostComplexStructure I n M //
      ∀ x, (hσ.symplecticFormAt x).Compatible (J.almostComplexStructureAt x)} := by
  intro _
  obtain ⟨J₀, h₀⟩ := hσ.exists_compatible_contMDiff (n := n)
  exact (contractible_iff_id_nullhomotopic _).2 ⟨⟨J₀, h₀⟩,
    ⟨(compatibleCayleyContraction e U hU hσ J₀ hcover h₀).toHomotopy⟩⟩

end ContMDiffAlmostComplexStructure

namespace SmoothAlmostComplexStructure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*}
  (e : ι → Trivialization (E →L[ℝ] E)
    (π (E →L[ℝ] E) (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)))
  [∀ i, MemTrivializationAtlas (e i)]
  (U : ι → Opens M) (hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet)
  {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate) {J₀ : SmoothAlmostComplexStructure I M}

variable (J₀) in
/-- *The Cayley contraction of tame smooth almost complex structures.* Let {lean}`J₀` be a smooth
almost complex structure compatible with a nondegenerate two-form {lean}`σ`. This is the deformation
{name}`TauCeti.ContMDiffAlmostComplexStructure.tameCayleyContraction` at regularity $`\top`,
transported through {name}`toContMDiffSubtypeHomeomorph`: at time $`t` it multiplies the Cayley
coordinate at {lean}`J₀` of a {lean}`σ`-tame smooth structure by $`1 - t`. For the $`C^{\infty}`
topology of a covering frame system of $`\operatorname{End}(TM)`, it is a homotopy from the identity
to the constant map at {lean}`J₀` which fixes {lean}`J₀`. -/
def tameCayleyContraction (hcover : ∀ x, ∃ i, x ∈ U i) (h₀ : σ.Compatible J₀) :
    let _ := frameTopology e U hU
    ContinuousMap.HomotopyRel
      (ContinuousMap.id {J : SmoothAlmostComplexStructure I M // σ.Tames J})
      (ContinuousMap.const _ ⟨J₀, h₀.tames⟩) {⟨J₀, h₀.tames⟩} :=
  let _ := frameTopology e U hU
  let _ := ContMDiffAlmostComplexStructure.frameTopology (n := ⊤) e U hU
  let Ψ := (Homeomorph.subtype (p := σ.Tames) (.refl _) fun _ ↦ hσ.tames_iff).trans
    (toContMDiffSubtypeHomeomorph e U hU _)
  let F := ContMDiffAlmostComplexStructure.tameCayleyContraction e U hU hσ (J₀.toContMDiff ⊤)
    hcover (hσ.compatible_toContMDiff h₀ ⊤)
  (((F.precomp Ψ.toContinuousMap).compContinuousMap Ψ.symm.toContinuousMap).cast
    (g₀ := .id _) (g₁ := .const _ (⟨J₀, h₀.tames⟩ : {J // σ.Tames J}))
    (ContinuousMap.ext Ψ.symm_apply_apply)
    (ContinuousMap.ext fun _ ↦ Subtype.ext ((coe_toContMDiffSubtypeHomeomorph_symm_apply e U hU _
      _).trans (toContMDiff_toSmooth J₀)))).mono
    (Set.singleton_subset_iff.2 (Subtype.ext (coe_toContMDiffSubtypeHomeomorph_apply e U hU _ _)))

/-- At regularity $`\top`, the structure {name}`tameCayleyContraction` assigns to {lean}`J` at time
{lean}`t` is the one {name}`TauCeti.ContMDiffAlmostComplexStructure.tameCayleyContraction` assigns
to {lean}`J` at regularity $`\top`. -/
@[simp]
theorem toContMDiff_tameCayleyContraction (hcover : ∀ x, ∃ i, x ∈ U i) (h₀ : σ.Compatible J₀)
    (t : unitInterval) (J : {J : SmoothAlmostComplexStructure I M // σ.Tames J}) :
    let _ := frameTopology e U hU
    let _ := ContMDiffAlmostComplexStructure.frameTopology (n := ⊤) e U hU
    (tameCayleyContraction e U hU hσ J₀ hcover h₀ (t, J)).val.toContMDiff ⊤ =
      (ContMDiffAlmostComplexStructure.tameCayleyContraction e U hU hσ (J₀.toContMDiff ⊤) hcover
        (hσ.compatible_toContMDiff h₀ ⊤)
        (t, toContMDiffSubtypeHomeomorph e U hU _ ⟨J.val, hσ.tames_iff.mp J.property⟩)).val := by
  intro _ _
  rw [tameCayleyContraction]
  simp only [ContinuousMap.HomotopyRel.mono_apply, ContinuousMap.HomotopyRel.cast_apply,
    ContinuousMap.HomotopyRel.compContinuousMap_apply, ContinuousMap.HomotopyRel.precomp_apply]
  exact (congrArg (·.toContMDiff ⊤) (coe_toContMDiffSubtypeHomeomorph_symm_apply e U hU _ _)).trans
    (ContMDiffAlmostComplexStructure.toSmooth_toContMDiff _)

/-- *The smooth Cayley contraction at every point.* At every point {lean}`x`, the structure
{name}`tameCayleyContraction` assigns to {lean}`J` at time {lean}`t` has linear Cayley coordinate at
{lean}`J₀` equal to $`1 - t` times that of {lean}`J`. -/
@[simp]
theorem cayley_almostComplexStructureAt_tameCayleyContraction (hcover : ∀ x, ∃ i, x ∈ U i)
    (h₀ : σ.Compatible J₀) (t : unitInterval)
    (J : {J : SmoothAlmostComplexStructure I M // σ.Tames J}) (x : M) :
    let _ := frameTopology e U hU
    (J₀.almostComplexStructureAt x).cayley
        ((tameCayleyContraction e U hU hσ J₀ hcover h₀ (t, J)).val.almostComplexStructureAt x) =
      (unitInterval.symm t : ℝ) •
        (J₀.almostComplexStructureAt x).cayley (J.val.almostComplexStructureAt x) := by
  intro _
  let _ := ContMDiffAlmostComplexStructure.frameTopology (n := ⊤) e U hU
  set K := toContMDiffSubtypeHomeomorph e U hU (fun x ↦ (hσ.symplecticFormAt x).Tames)
    ⟨J.val, hσ.tames_iff.mp J.property⟩
  have hK : K.val = J.val.toContMDiff ⊤ := coe_toContMDiffSubtypeHomeomorph_apply e U hU _ _
  have h := ContMDiffAlmostComplexStructure.cayley_almostComplexStructureAt_tameCayleyContraction
    e U hU hσ hcover (hσ.compatible_toContMDiff h₀ ⊤) t K x
  rw [← toContMDiff_tameCayleyContraction e U hU hσ hcover h₀ t J, hK] at h
  simpa only [toContMDiff_almostComplexStructureAt] using h

/-- *The smooth Cayley contraction is the linear Cayley contraction at every point.* At every point
{lean}`x`, the structure {name}`tameCayleyContraction` assigns to {lean}`J` at time {lean}`t`
induces on the tangent space the complex structure that the linear contraction
{name}`TauCeti.SymplecticForm.Compatible.cayleyContraction` onto {lean}`J₀ x` assigns to
{lean}`J.val x` at time {lean}`t`. -/
theorem almostComplexStructureAt_tameCayleyContraction (hcover : ∀ x, ∃ i, x ∈ U i)
    (h₀ : σ.Compatible J₀) (t : unitInterval)
    (J : {J : SmoothAlmostComplexStructure I M // σ.Tames J}) (x : M) :
    let _ := frameTopology e U hU
    (tameCayleyContraction e U hU hσ J₀ hcover h₀ (t, J)).val.almostComplexStructureAt x =
      (SymplecticForm.Compatible.cayleyContraction (V := E) (hσ.compatible_iff.mp h₀ x)
        (t, ⟨J.val.almostComplexStructureAt x, hσ.tames_iff.mp J.property x⟩)).val := by
  intro _
  refine (hσ.compatible_iff.mp h₀ x).eq_of_cayley_eq
    (hσ.tames_iff.mp (tameCayleyContraction e U hU hσ J₀ hcover h₀ (t, J)).property x)
    (SymplecticForm.Compatible.cayleyContraction (V := E) (hσ.compatible_iff.mp h₀ x) _).property ?_
  rw [cayley_almostComplexStructureAt_tameCayleyContraction]
  exact (SymplecticForm.Compatible.cayley_cayleyContraction (V := E) (hσ.compatible_iff.mp h₀ x) t
    ⟨J.val.almostComplexStructureAt x, hσ.tames_iff.mp J.property x⟩).symm

/-- *The smooth Cayley contraction keeps compatible structures compatible.* If {lean}`J` is
compatible with {lean}`σ`, so is the structure {name}`tameCayleyContraction` assigns to it at every
time. -/
theorem compatible_tameCayleyContraction (hcover : ∀ x, ∃ i, x ∈ U i) (h₀ : σ.Compatible J₀)
    (t : unitInterval) {J : {J : SmoothAlmostComplexStructure I M // σ.Tames J}}
    (hJ : σ.Compatible J.val) :
    let _ := frameTopology e U hU
    σ.Compatible (tameCayleyContraction e U hU hσ J₀ hcover h₀ (t, J)).val := by
  intro _
  refine hσ.compatible_iff.mpr fun x ↦ ?_
  rw [← (h₀.compatibleAt x).cayley_mem_compatibleCayleyBall_iff
      (hσ.tames_iff.mp (tameCayleyContraction e U hU hσ J₀ hcover h₀ (t, J)).property x),
    cayley_almostComplexStructureAt_tameCayleyContraction]
  exact (h₀.compatibleAt x).smul_cayley_mem_compatibleCayleyBall (hJ.compatibleAt x)
    (unitInterval.abs_coe_le_one _)

variable (J₀) in
/-- *The Cayley contraction of compatible smooth almost complex structures.* Let {lean}`J₀` be a
smooth almost complex structure compatible with a nondegenerate two-form {lean}`σ`. The restriction
of {name}`tameCayleyContraction` to the {lean}`σ`-compatible smooth structures is, for the
$`C^{\infty}` topology of a covering frame system of $`\operatorname{End}(TM)`, a homotopy from the
identity to the constant map at {lean}`J₀` which fixes {lean}`J₀`. -/
def compatibleCayleyContraction (hcover : ∀ x, ∃ i, x ∈ U i) (h₀ : σ.Compatible J₀) :
    let _ := frameTopology e U hU
    ContinuousMap.HomotopyRel
      (ContinuousMap.id {J : SmoothAlmostComplexStructure I M // σ.Compatible J})
      (ContinuousMap.const _ ⟨J₀, h₀⟩) {⟨J₀, h₀⟩} :=
  let _ := frameTopology e U hU
  (tameCayleyContraction e U hU hσ J₀ hcover h₀).restrictSubtype (fun _ hJ ↦ hJ.tames) h₀
    fun t _ hJ ↦ compatible_tameCayleyContraction e U hU hσ hcover h₀ t hJ

/-- The deformation {name}`compatibleCayleyContraction` is {name}`tameCayleyContraction` on the
compatible smooth structures. -/
@[simp]
theorem coe_compatibleCayleyContraction_apply (hcover : ∀ x, ∃ i, x ∈ U i)
    (h₀ : σ.Compatible J₀) (t : unitInterval)
    (J : {J : SmoothAlmostComplexStructure I M // σ.Compatible J}) :
    let _ := frameTopology e U hU
    (compatibleCayleyContraction e U hU hσ J₀ hcover h₀ (t, J) : SmoothAlmostComplexStructure I M) =
      tameCayleyContraction e U hU hσ J₀ hcover h₀ (t, ⟨J, J.property.tames⟩) := by
  intro _
  exact ContinuousMap.HomotopyRel.coe_restrictSubtype_apply ..

include hσ in
/-- *The tame smooth almost complex structures form a contractible space.* On a Hausdorff σ-compact
manifold with finite-dimensional model, the smooth almost complex structures tamed by a
nondegenerate two-form {lean}`σ` form a contractible space for the $`C^{\infty}` topology of any
covering frame system of $`\operatorname{End}(TM)`. -/
theorem contractibleSpace_tames_frameTopology [T2Space M] [SigmaCompactSpace M]
    (hcover : ∀ x, ∃ i, x ∈ U i) :
    let _ := frameTopology e U hU
    ContractibleSpace {J : SmoothAlmostComplexStructure I M // σ.Tames J} := by
  intro _
  obtain ⟨J₀, h₀⟩ := hσ.exists_compatible
  exact (contractible_iff_id_nullhomotopic _).2 ⟨⟨J₀, h₀.tames⟩,
    ⟨(tameCayleyContraction e U hU hσ J₀ hcover h₀).toHomotopy⟩⟩

include hσ in
/-- *The compatible smooth almost complex structures form a contractible space.* On a Hausdorff
σ-compact manifold with finite-dimensional model, the smooth almost complex structures compatible
with a nondegenerate two-form {lean}`σ` form a contractible space for the $`C^{\infty}` topology of
any covering frame system of $`\operatorname{End}(TM)`. -/
theorem contractibleSpace_compatible_frameTopology [T2Space M] [SigmaCompactSpace M]
    (hcover : ∀ x, ∃ i, x ∈ U i) :
    let _ := frameTopology e U hU
    ContractibleSpace {J : SmoothAlmostComplexStructure I M // σ.Compatible J} := by
  intro _
  obtain ⟨J₀, h₀⟩ := hσ.exists_compatible
  exact (contractible_iff_id_nullhomotopic _).2 ⟨⟨J₀, h₀⟩,
    ⟨(compatibleCayleyContraction e U hU hσ J₀ hcover h₀).toHomotopy⟩⟩

end SmoothAlmostComplexStructure

end TauCeti
