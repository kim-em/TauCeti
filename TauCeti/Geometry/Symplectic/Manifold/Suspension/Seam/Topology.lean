/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.Suspension.Seam.Family
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Pullback.Topology
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Cayley.Topology
import scripts.DocRoles

set_option doc.verso true

/-!
# Continuity of the seam data in the initial almost complex structure

Let $`\varphi` be a symplectomorphism of a manifold $`M` with symplectic form $`\sigma`, and let
$`J_0` be a smooth almost complex structure compatible with $`\sigma`. The seam-compatible vertical
family of the mapping torus of $`\varphi` is built from $`J_0` alone
({module}`TauCeti.Geometry.Symplectic.Manifold.Suspension.Seam.Family`): out of the structures
$`J_k = (\varphi^k)^* J_0` ({name}`TauCeti.SmoothMappingTorus.seamStructure`), the Cayley collar
path from $`J_0` to $`\varphi^* J_0` ({name}`TauCeti.SmoothMappingTorus.seamPath`), and its seam
extension $`t \mapsto (\varphi^{\lfloor t \rfloor})^* \gamma(t - \lfloor t \rfloor)`
({name}`TauCeti.SmoothMappingTorus.seamExtension`), whose value at time $`t` is the structure of the
family on the fibres over $`t`.

This file shows that these data depend continuously on $`J_0` for the $`C^{\infty}` topology of
compact convergence of all derivatives on $`M`
({name}`TauCeti.SmoothAlmostComplexStructure.frameTopology`, in a covering frame system of
$`\operatorname{End}(TM)`). The structures $`J_k` are continuous in $`J_0`, since pulling back along
the diffeomorphism $`\varphi^k` is
({name}`TauCeti.SmoothAlmostComplexStructure.continuous_pullback_frameTopology`). The Cayley collar
path is continuous jointly in the compatible structure $`J_0` and the time $`t`, since Cayley paths
depend continuously on their endpoints and time
({name}`TauCeti.SmoothTwoForm.Compatible.continuous_cayleyPath_family_frameTopology`). So is the
seam extension: on each open slab $`k - 1/3 < t < k + 4/3` it is the pullback by $`\varphi^k` of the
collar path at time $`t - k` ({name}`TauCeti.SmoothMappingTorus.seamExtension_seamPath_of_mem_Icc`),
the neighbouring pieces agreeing on the collars, so the floor in its definition causes no jump. No
compactness of $`M` is needed.

## Main results

All declarations are in the namespace {name}`TauCeti.SmoothMappingTorus`.

* {forward (full := TauCeti.SmoothMappingTorus.continuous_seamStructure_frameTopology)}`continuous_seamStructure_frameTopology`:
  the structures $`(\varphi^k)^* J_0` are continuous in $`J_0`.
* {forward (full := TauCeti.SmoothMappingTorus.continuous_seamPath_frameTopology)}`continuous_seamPath_frameTopology`:
  the Cayley collar path from $`J_0` to $`\varphi^* J_0` is continuous jointly in the compatible
  structure $`J_0` and the time.
* {forward (full := TauCeti.SmoothMappingTorus.continuous_seamExtension_seamPath_frameTopology)}`continuous_seamExtension_seamPath_frameTopology`:
  so is its seam extension, the time-$`t` structure of the seam-compatible vertical family.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 3.2 (spaces of almost complex structures with the
  $`C^{\infty}` topology).
* Michael Hutchings and Michael Sullivan, _The periodic Floer homology of a Dehn twist_, Algebraic
  & Geometric Topology 5 (2005), 301–354, Section 2 (admissible almost complex structures on
  $`\mathbb{R} \times Y_{\varphi}`).
-/

public section

noncomputable section

open Bundle Set TopologicalSpace
open scoped Manifold ContDiff Topology

namespace TauCeti.SmoothMappingTorus

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {ι : Type*}
  (e : ι → Trivialization (E →L[ℝ] E)
    (π (E →L[ℝ] E) (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)))
  [∀ i, MemTrivializationAtlas (e i)]
  (U : ι → Opens M) (hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet) (hcover : ∀ x, ∃ i, x ∈ U i)
  {φ : M ≃ₘ⟮I, I⟯ M} {σ : SmoothTwoForm I M} (hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ)

include hcover

/-- The structure $`J_k = (\varphi^k)^* J_0` depends continuously on $`J_0` for the $`C^{\infty}`
topology of a covering frame system of $`\operatorname{End}(TM)`. -/
theorem continuous_seamStructure_frameTopology (k : ℤ) :
    let _ := SmoothAlmostComplexStructure.frameTopology e U hU
    Continuous fun J₀ : SmoothAlmostComplexStructure I M ↦ seamStructure φ J₀ k := by
  intro _
  refine (SmoothAlmostComplexStructure.continuous_pullback_frameTopology e U hU e U hU hcover
    (φ ^ k)).congr fun J₀ ↦ ?_
  have h := pullback_zpow_seamStructure (φ := φ) (J₀ := J₀) 0 k
  rwa [seamStructure_zero, zero_add] at h

include hσ

/-- *The Cayley collar path depends continuously on $`J_0` and the time.* The structure at time $`t`
of the Cayley collar path from a {lean}`σ`-compatible $`J_0` to $`\varphi^* J_0` depends
continuously on the pair $`(J_0, t)`, for the $`C^{\infty}` topology of a covering frame system of
$`\operatorname{End}(TM)` on the compatible structures. -/
theorem continuous_seamPath_frameTopology :
    let _ := SmoothAlmostComplexStructure.frameTopology e U hU
    Continuous fun q : {J₀ : SmoothAlmostComplexStructure I M // σ.Compatible J₀} × ℝ ↦
      seamPath hσ q.1.property q.2 := by
  intro _
  have hJ (k : ℤ) : Continuous fun q : {J₀ : SmoothAlmostComplexStructure I M //
      σ.Compatible J₀} × ℝ ↦ seamStructure φ q.1.val k :=
    (continuous_seamStructure_frameTopology e U hU hcover k).comp
      (continuous_subtypeVal.comp continuous_fst)
  -- The Cayley collar path is the Cayley path from `J₀` to `φ^* J₀` at time `3 t - 1`.
  refine (SmoothTwoForm.Compatible.continuous_cayleyPath_family_frameTopology e U hU hcover
    (fun q ↦ compatible_seamStructure hσ q.1.property 0)
    (fun q ↦ (compatible_seamStructure hσ q.1.property (0 + 1)).tames) (τ := fun q ↦ 3 * q.2 - 1)
    ((continuous_const.mul continuous_snd).sub continuous_const) (hJ 0) (hJ (0 + 1))).congr
      fun q ↦ ?_
  rw [← pullback_zpow_seamPath hσ q.1.property 0 q.2, zpow_zero,
    SmoothAlmostComplexStructure.pullback_one]

/-- *The seam-compatible vertical structures depend continuously on $`J_0` and the time.* The
structure at time $`t` of the seam extension of the Cayley collar path from a {lean}`σ`-compatible
$`J_0`, the structure of the seam-compatible vertical family on the fibres over $`t`, depends
continuously on the pair $`(J_0, t)`, for the $`C^{\infty}` topology of a covering frame system of
$`\operatorname{End}(TM)` on the compatible structures. -/
theorem continuous_seamExtension_seamPath_frameTopology :
    let _ := SmoothAlmostComplexStructure.frameTopology e U hU
    Continuous fun q : {J₀ : SmoothAlmostComplexStructure I M // σ.Compatible J₀} × ℝ ↦
      seamExtension φ (seamPath hσ q.1.property) q.2 := by
  intro _
  refine continuous_iff_continuousAt.2 fun q₀ ↦ ?_
  -- Near `q₀`, with `k = ⌊t₀⌋`, the time lies in the open slab `k - 1/3 < t < k + 4/3`, on which
  -- the seam extension is the pullback by `φ ^ k` of the Cayley collar path at time `t - k`.
  set k := ⌊q₀.2⌋
  have hslab : ∀ᶠ q : {J₀ : SmoothAlmostComplexStructure I M // σ.Compatible J₀} × ℝ in 𝓝 q₀,
      q.2 ∈ Icc ((k : ℝ) - 1 / 3) (k + 4 / 3) := by
    refine (continuous_snd.tendsto q₀).eventually (Icc_mem_nhds ?_ ?_)
    · linarith [Int.floor_le q₀.2]
    · linarith [Int.lt_floor_add_one q₀.2]
  have hcont : Continuous fun q : {J₀ : SmoothAlmostComplexStructure I M // σ.Compatible J₀} × ℝ ↦
      (seamPath hσ q.1.property (q.2 - k)).pullback (φ ^ k) :=
    (SmoothAlmostComplexStructure.continuous_pullback_frameTopology e U hU e U hU hcover
      (φ ^ k)).comp ((continuous_seamPath_frameTopology e U hU hcover hσ).comp
        (continuous_fst.prodMk (continuous_snd.sub continuous_const)))
  exact hcont.continuousAt.congr (hslab.mono fun q hq ↦
    (seamExtension_seamPath_of_mem_Icc hσ q.1.property hq).symm)

end TauCeti.SmoothMappingTorus
