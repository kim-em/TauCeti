/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.SphereBundle.LocallyTrivial
import scripts.DocRoles

set_option doc.verso true

/-!
# Fibres of a unit sphere bundle

For a topological fibre bundle $`E \to B` whose fibres carry norms, the unit sphere $`S(E_b)` of the
fibre over $`b : B` embeds into the unit sphere bundle $`S(E)`
({name}`TauCeti.sphereBundleFiberIncl`, {name}`TauCeti.isEmbedding_sphereBundleFiberIncl`, both in
{module}`TauCeti.Topology.VectorBundle.SphereBundle.Basic`), with range the fibre the preimage of
$`\{b\}` under {name}`TauCeti.sphereBundleProj` applied to $`F` and $`E` over $`b`
({name}`TauCeti.range_sphereBundleFiberIncl`). When $`B` is $`T_1` this is a closed embedding
({forward}`TauCeti.isClosedEmbedding_sphereBundleFiberIncl`), and in general $`S(E_b)` is
homeomorphic to that fibre ({forward}`TauCeti.sphereBundleFiberHomeomorph`).

For a real vector bundle whose fibre norm is continuous on the total space, the projection
$`S(E) \to B` is a Serre fibration ({name}`TauCeti.TopCat.mem_serreFibrations_sphereBundleProj`), so
over an $`m`-connected base ($`\pi_k(B, b)` trivial for $`k \le m`) the fibre inclusion
$`S(E_b) \to S(E)` is an $`m`-connected map ({forward}`TauCeti.isNConnected_sphereBundleFiberIncl`).
This is the connectivity input comparing a fibre sphere with the total space of a sphere bundle over
a highly connected base in Barraud–Damian–Humilière–Oancea, Proposition 6.23.

## Main declarations

* {forward}`TauCeti.isClosedEmbedding_sphereBundleFiberIncl`: over a $`T_1` base the fibre inclusion
  $`S(E_b) \to S(E)` is a closed embedding.
* {forward}`TauCeti.sphereBundleFiberHomeomorph`: a homeomorphism
  $`S(E_b) \simeq_t \operatorname{sphereBundleProj}(F, E)^{-1}(\{b\})`.
* {forward}`TauCeti.isNConnected_sphereBundleFiberIncl`: $`S(E_b) \to S(E)` is $`m`-connected over
  an $`m`-connected base.

## References

* N. Steenrod, _The Topology of Fibre Bundles_, Princeton University Press, 1951, §§12.1–12.2 and
  §17.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Proposition 6.23.
-/

public section

noncomputable section

open Bundle Metric Set Topology
open scoped Topology.Homotopy

universe w

namespace TauCeti

section Fiber

variable {B : Type w} [TopologicalSpace B] {F : Type*} [NormedAddCommGroup F]
  {E : B → Type w} [TopologicalSpace (TotalSpace F E)] [∀ b, NormedAddCommGroup (E b)]
  [FiberBundle F E]

@[simp]
theorem sphereBundleFiberIncl_unitSphereOfSphereBundle (q : sphereBundle F E) :
    sphereBundleFiberIncl F E q.val.proj (unitSphereOfSphereBundle q) = q :=
  Subtype.ext (by simp)

@[simp]
theorem sphereBundleProj_comp_sphereBundleFiberIncl (b : B) :
    (sphereBundleProj F E).comp (sphereBundleFiberIncl F E b) = ContinuousMap.const _ b := by
  ext p
  simp

variable (F E)

/-- The inclusion $`S(E_b) \to S(E)` is injective. -/
theorem sphereBundleFiberIncl_injective (b : B) :
    Function.Injective (sphereBundleFiberIncl F E b) :=
  (isEmbedding_sphereBundleFiberIncl F E b).injective

/-- When the base is $`T_1`, the inclusion $`S(E_b) \to S(E)` is a closed embedding. -/
theorem isClosedEmbedding_sphereBundleFiberIncl [T1Space B] (b : B) :
    IsClosedEmbedding (sphereBundleFiberIncl F E b) where
  toIsEmbedding := isEmbedding_sphereBundleFiberIncl F E b
  isClosed_range := by
    rw [range_sphereBundleFiberIncl]
    exact isClosed_singleton.preimage (sphereBundleProj F E).continuous

/-- *Homeomorphism onto a fibre of the sphere bundle.* The unit sphere $`S(E_b)` is homeomorphic
to the fibre of $`S(E) \to B` over {lean}`b`. -/
def sphereBundleFiberHomeomorph (b : B) :
    sphere (0 : E b) 1 ≃ₜ sphereBundleProj F E ⁻¹' {b} :=
  (isEmbedding_sphereBundleFiberIncl F E b).toHomeomorph.trans
    (Homeomorph.setCongr (range_sphereBundleFiberIncl F E b))

variable {F E}

@[simp]
theorem coe_sphereBundleFiberHomeomorph_apply (b : B) (p : sphere (0 : E b) 1) :
    (sphereBundleFiberHomeomorph F E b p : sphereBundle F E) = sphereBundleFiberIncl F E b p :=
  (rfl)

@[simp]
theorem sphereBundleFiberIncl_sphereBundleFiberHomeomorph_symm (b : B)
    (q : sphereBundleProj F E ⁻¹' {b}) :
    sphereBundleFiberIncl F E b ((sphereBundleFiberHomeomorph F E b).symm q) = q :=
  congrArg Subtype.val ((sphereBundleFiberHomeomorph F E b).apply_symm_apply q)

end Fiber

end TauCeti

namespace Bundle.Trivialization

open TauCeti

variable {B : Type w} [TopologicalSpace B] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type w} [TopologicalSpace (TotalSpace F E)] [∀ b, NormedAddCommGroup (E b)]
  [∀ b, NormedSpace ℝ (E b)] [FiberBundle F E] [VectorBundle ℝ F E]

/-- Over its base set, the induced sphere-bundle chart reads a point of the fibre sphere $`S(E_b)`
by normalizing its coordinates in {lean}`e`. -/
theorem coe_sphereBundle_sphereBundleFiberIncl (e : Trivialization F (π F E)) [e.IsLinear ℝ]
    (hnorm : Continuous fun v : TotalSpace F E ↦ ‖v.snd‖) {b : B} (hb : b ∈ e.baseSet)
    (p : sphere (0 : E b) 1) :
    ((e.sphereBundle hnorm (sphereBundleFiberIncl F E b p)).2 : F) =
      NormedSpace.normalize (e ⟨b, (p : E b)⟩).2 := by
  rw [e.coe_sphereBundle_apply_snd hnorm (by rwa [coe_sphereBundleFiberIncl_apply]),
    coe_sphereBundleFiberIncl_apply]

end Bundle.Trivialization

namespace TauCeti

section LocallyTrivial

variable {B : Type w} [TopologicalSpace B] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type w} [TopologicalSpace (TotalSpace F E)] [∀ b, NormedAddCommGroup (E b)]
  [∀ b, NormedSpace ℝ (E b)] [FiberBundle F E] [VectorBundle ℝ F E]

/-- *Connectivity of the sphere-fibre inclusion over a highly connected base.* If the fibre norm is
continuous on the total space and $`\pi_k(B, b)` is trivial for every $`k \le m`, then the fibre
inclusion $`S(E_b) \to S(E)` is an {lean}`m`-connected map: it induces bijections on $`\pi_k` for
$`k < m` and a surjection on $`\pi_m`. -/
theorem isNConnected_sphereBundleFiberIncl (hnorm : Continuous fun v : TotalSpace F E ↦ ‖v.snd‖)
    {b : B} {m : ℕ} (hB : ∀ k ≤ m, Subsingleton (π_ k B b)) :
    (sphereBundleFiberIncl F E b).IsNConnected m := by
  let p : _root_.TopCat.of (sphereBundle F E) ⟶ _root_.TopCat.of B :=
    _root_.TopCat.ofHom (sphereBundleProj F E)
  have hfib : (p.fiberι b).hom.IsNConnected m :=
    TopCat.isNConnected_fiberι_of_mem_serreFibrations
      (TopCat.mem_serreFibrations_sphereBundleProj F E hnorm) hB
  let φ : sphere (0 : E b) 1 ≃ₜ p.fiber b :=
    (sphereBundleFiberHomeomorph F E b).trans ((Homeomorph.refl _).subtype fun _ ↦ Iff.rfl)
  convert hfib.comp (φ.toHomotopyEquiv.isWeakHomotopyEquivalence.isNConnected m) using 1
  ext x : 1
  exact (TopCat.Hom.fiberι_apply p b (φ x)).symm

end LocallyTrivial

end TauCeti
