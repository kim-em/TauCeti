/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.MappingTorus.Lift
public import TauCeti.Topology.MappingTorus.Symm
import scripts.DocRoles

set_option doc.verso true

/-!
# Reversing time on the smooth mapping torus

For a diffeomorphism $`\varphi` of a manifold $`M`, the smooth mapping torus
$`Y_{\varphi} = (\mathbb{R} \times M) / ((t + 1, x) \sim (t, \varphi x))`
({name}`TauCeti.SmoothMappingTorus`) and the mapping torus $`Y_{\varphi^{-1}}` of the inverse are
exchanged by reversing the real coordinate: $`[t, x] \mapsto [1 - t, x]` is well defined, since
$`[1 - (t + 1), x] = [1 - t, \varphi x]` in $`Y_{\varphi^{-1}}`. This is the *time reversal*
{forward}`TauCeti.SmoothMappingTorus.symmMap` φ. It is smooth
({forward}`TauCeti.SmoothMappingTorus.contMDiff_symmMap`), and under the homeomorphisms of the
smooth mapping tori with the topological ones
({name}`TauCeti.SmoothMappingTorus.homeomorphMappingTorus`), it is the reversal
$`[x, t] \mapsto [x, 1 - t]` of the topological mapping torus of $`\varphi^{-1}`
({name}`TauCeti.MappingTorus.symmHomeomorph`;
{forward}`TauCeti.SmoothMappingTorus.homeomorphMappingTorus_symmMap`).

Reversing the time of a section of $`Y_{\varphi}` over the circle gives a section of
$`Y_{\varphi^{-1}}`, so the time reversal relates the spaces of sections, and the classes of the
tori they sweep out, for $`\varphi` and for $`\varphi^{-1}`.

## Main definitions

* {forward}`TauCeti.SmoothMappingTorus.symmMap` φ: the time reversal
  $`Y_{\varphi} \to Y_{\varphi^{-1}}`, $`[t, x] \mapsto [1 - t, x]`.

## Main results

* {forward}`TauCeti.SmoothMappingTorus.symmMap_mk`: the time reversal sends $`[t, x]` to
  $`[1 - t, x]`.
* {forward}`TauCeti.SmoothMappingTorus.proj_symmMap`: it covers the reflection of the circle.
* {forward}`TauCeti.SmoothMappingTorus.mfderiv_symmMap_mfderiv_mk`: its differential carries the
  differential of the fibre inclusion over $`t` to that of the fibre inclusion over $`1 - t`.
* {forward}`TauCeti.SmoothMappingTorus.continuous_symmMap`,
  {forward}`TauCeti.SmoothMappingTorus.contMDiff_symmMap`: it is continuous and smooth.
* {forward}`TauCeti.SmoothMappingTorus.homeomorphMappingTorus_symmMap`: it is the reversal of the
  topological mapping torus.
-/

public noncomputable section

open Function
open scoped Manifold ContDiff

namespace TauCeti

namespace SmoothMappingTorus

open Cover

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {n : WithTop ℕ∞} (φ : M ≃ₘ^n⟮I, I⟯ M)

/-- *The time reversal* $`Y_{\varphi} \to Y_{\varphi^{-1}}` of mapping tori,
$`[t, x] \mapsto [1 - t, x]`. It is well defined because $`[1 - (t + 1), x] = [1 - t, \varphi x]` in
the mapping torus of $`\varphi^{-1}`. -/
def symmMap : SmoothMappingTorus φ → SmoothMappingTorus φ.symm :=
  lift φ (fun t x ↦ mk φ.symm (1 - t) x) fun t x ↦ by
    rw [show 1 - t = 1 - (t + 1) + 1 by ring, mk_add_one, Diffeomorph.symm_apply_apply]

/-- The time reversal sends $`[t, x]` to $`[1 - t, x]`. -/
@[simp]
theorem symmMap_mk (t : ℝ) (x : M) : symmMap φ (mk φ t x) = mk φ.symm (1 - t) x :=
  lift_mk φ _ t x

/-- On $`\mathbb{R} \times M`, the time reversal is $`(t, x) \mapsto (1 - t, x)` followed by the
quotient map of $`Y_{\varphi^{-1}}`. -/
theorem symmMap_comp_uncurry_mk :
    symmMap φ ∘ uncurry (mk φ) = uncurry (mk φ.symm) ∘ Prod.map (fun t ↦ 1 - t) id :=
  lift_comp_uncurry_mk φ _

/-- The time reversal covers the reflection $`\theta \mapsto -\theta` of the circle. -/
@[simp]
theorem proj_symmMap (z : SmoothMappingTorus φ) : proj φ.symm (symmMap φ z) = -proj φ z := by
  obtain ⟨⟨t, x⟩, rfl⟩ := uncurry_mk_surjective φ z
  rw [uncurry_apply_pair, symmMap_mk, proj_mk, proj_mk, AddCircle.coe_sub, AddCircle.coe_period,
    zero_sub]

/-- The time reversal is continuous. -/
theorem continuous_symmMap : Continuous (symmMap φ) :=
  (continuous_lift_iff φ _).2 <| (continuous_uncurry_mk φ.symm).comp
    ((continuous_const.sub continuous_fst).prodMk continuous_snd)

/-- The time reversal is smooth. -/
theorem contMDiff_symmMap [T2Space M] [LocallyCompactSpace M] [IsManifold I n M] :
    ContMDiff (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) n (symmMap φ) :=
  (contMDiff_lift_iff φ _ le_rfl).2 <| (contMDiff_uncurry_mk φ.symm).comp
    ((contDiff_const.sub contDiff_id).contMDiff.prodMap contMDiff_id)

/-- The time reversal carries the fibre inclusion $`x \mapsto [t, x]` of $`Y_{\varphi}` to the fibre
inclusion $`x \mapsto [1 - t, x]` of $`Y_{\varphi^{-1}}`, and so their differentials:
$`d(\operatorname{symmMap}) \circ d(\iota_t) = d(\iota'_{1 - t})`. -/
theorem mfderiv_symmMap_mfderiv_mk [T2Space M] [LocallyCompactSpace M] [IsManifold I n M]
    (hn : n ≠ 0) (t : ℝ) (x : M) (v : TangentSpace I x) :
    mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (symmMap φ) (mk φ t x)
        (mfderiv I (𝓘(ℝ).prod I) (mk φ t) x v) =
      mfderiv I (𝓘(ℝ).prod I) (mk φ.symm (1 - t)) x v := by
  have h : symmMap φ ∘ mk φ t = mk φ.symm (1 - t) := funext fun y ↦ symmMap_mk φ t y
  rw [← h]
  exact (mfderiv_comp_apply_of_eq x ((contMDiff_symmMap φ _).mdifferentiableAt hn)
    ((contMDiff_mk φ t x).mdifferentiableAt hn) rfl v).symm

/-- *The time reversal is the reversal of the topological mapping torus.* Through the homeomorphisms
of the smooth mapping tori of {lean}`φ` and $`\varphi^{-1}` with the topological mapping tori of
$`\varphi^{-1}` and {lean}`φ`, the time reversal $`[t, x] \mapsto [1 - t, x]` is the reversal
$`[x, t] \mapsto [x, 1 - t]` ({name}`TauCeti.MappingTorus.symmHomeomorph`). -/
theorem homeomorphMappingTorus_symmMap (z : SmoothMappingTorus φ) :
    homeomorphMappingTorus φ.symm (symmMap φ z) =
      MappingTorus.symmHomeomorph φ.toHomeomorph.symm (homeomorphMappingTorus φ z) := by
  obtain ⟨⟨t, x⟩, rfl⟩ := uncurry_mk_surjective φ z
  rw [uncurry_apply_pair, symmMap_mk, homeomorphMappingTorus_mk, homeomorphMappingTorus_mk,
    MappingTorus.symmHomeomorph_mk]
  simp only [Diffeomorph.symm_toHomeomorph, Homeomorph.symm_symm]

end SmoothMappingTorus

end TauCeti
