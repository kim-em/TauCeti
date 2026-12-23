/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.Regular
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Dual
import TauCeti.Analysis.Normed.Module.Dual.Adjoint

set_option doc.verso true

/-!
# The non-regular couple $`(C_0(\mathbb{N}, E), \mathcal{l}^{\infty}(\mathbb{N}, E))`

{forward (full := TauCeti.CompatibleCouple.c0LpInfty)}`CompatibleCouple.c0LpInfty` embeds
$`C_0(\mathbb{N}, E)` and $`\mathcal{l}^{\infty}(\mathbb{N}, E)` into
$`\mathcal{l}^{\infty}(\mathbb{N}, E)`. Its first projection
{name (full := TauCeti.CompatibleCouple.interFst)}`interFst` is surjective onto
$`C_0(\mathbb{N}, E)`, whereas {name (full := TauCeti.CompatibleCouple.interSnd)}`interSnd` is not
dense in $`\mathcal{l}^{\infty}(\mathbb{N}, E)` when $`E` is nontrivial. Thus one-sided density
suffices neither for {name (full := TauCeti.CompatibleCouple.IsRegular)}`CompatibleCouple.IsRegular`
nor for injectivity of dual restriction on the other endpoint, motivating the two-sided density
hypothesis in {name (full := TauCeti.CompatibleCouple.dual)}`CompatibleCouple.dual`.

## References

* J. Bergh and J. Löfström, _Interpolation Spaces. An Introduction_, Grundlehren 223,
  Springer, 1976, §2.7 and §4.2.
-/

public noncomputable section

open Filter Set Topology
open scoped ENNReal ZeroAtInfty

namespace TauCeti.CompatibleCouple

variable (𝕜 E : Type*) [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The compatible couple $`(C_0(\mathbb{N}, E), \mathcal{l}^{\infty}(\mathbb{N}, E))` inside
$`\mathcal{l}^{\infty}(\mathbb{N}, E)`, whose intersection is $`C_0(\mathbb{N}, E)`: dense in the
first endpoint and closed in the second. -/
def c0LpInfty : CompatibleCouple 𝕜 C₀(ℕ, E) (lp (fun _ : ℕ ↦ E) ∞) (lp (fun _ : ℕ ↦ E) ∞) where
  embed₀ := (ZeroAtInftyContinuousMap.toLpInfty 𝕜).toContinuousLinearMap
  embed₁ := ContinuousLinearMap.id 𝕜 _
  embed₀_injective := (ZeroAtInftyContinuousMap.toLpInfty 𝕜).injective
  embed₁_injective := Function.injective_id

@[simp] theorem c0LpInfty_embed₀ :
    (c0LpInfty 𝕜 E).embed₀ = (ZeroAtInftyContinuousMap.toLpInfty 𝕜).toContinuousLinearMap := (rfl)
@[simp] theorem c0LpInfty_embed₁ : (c0LpInfty 𝕜 E).embed₁ = ContinuousLinearMap.id 𝕜 _ := (rfl)

/-- The first projection from the intersection of
$`(C_0(\mathbb{N}, E), \mathcal{l}^{\infty}(\mathbb{N}, E))` onto $`C_0(\mathbb{N}, E)` is
surjective. -/
theorem c0LpInfty_interFst_surjective : Function.Surjective (c0LpInfty 𝕜 E).interFst := fun f =>
  ⟨⟨(f, ZeroAtInftyContinuousMap.toLpInfty 𝕜 f), by simp⟩, by simp⟩

/-- The intersection of $`(C_0(\mathbb{N}, E), \mathcal{l}^{\infty}(\mathbb{N}, E))` is dense in the
first endpoint $`C_0(\mathbb{N}, E)`. -/
theorem denseRange_c0LpInfty_interFst : DenseRange (c0LpInfty 𝕜 E).interFst :=
  (c0LpInfty_interFst_surjective 𝕜 E).denseRange

/-- When {lean}`E` is nontrivial, the intersection of
$`(C_0(\mathbb{N}, E), \mathcal{l}^{\infty}(\mathbb{N}, E))` is not dense in
$`\mathcal{l}^{\infty}(\mathbb{N}, E)`. -/
theorem not_denseRange_c0LpInfty_interSnd [Nontrivial E] :
    ¬ DenseRange (c0LpInfty 𝕜 E).interSnd := by
  intro hd; obtain ⟨e, he⟩ := exists_ne (0 : E)
  have he0 : 0 < ‖e‖ := norm_pos_iff.2 he
  let u : lp (fun _ : ℕ ↦ E) ∞ :=
    ⟨fun _ => e, memℓp_infty ⟨‖e‖, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩⟩
  obtain ⟨_, ⟨x, rfl⟩, hy⟩ := Metric.mem_closure_iff.1 (hd u) (‖e‖ / 2) (half_pos he0)
  obtain ⟨n, hn⟩ := (((by simpa using (zero_at_infty x.val.1).norm :
    Tendsto (fun n : ℕ => ‖x.val.1 n‖) atTop (𝓝 0))).eventually (gt_mem_nhds (half_pos he0))).exists
  have hcoord := lp.norm_apply_le_norm ENNReal.top_ne_zero (u - (c0LpInfty 𝕜 E).interSnd x) n
  have hx : x.val.2 = ZeroAtInftyContinuousMap.toLpInfty 𝕜 x.val.1 := by
    simpa using ((c0LpInfty 𝕜 E).mem_inter_iff.1 x.property).symm
  have hsub : ‖e‖ - ‖x.val.1 n‖ ≤ ‖(u - (c0LpInfty 𝕜 E).interSnd x) n‖ := by
    rw [FunLike.coe_sub, Pi.sub_apply, interSnd_apply, hx, ZeroAtInftyContinuousMap.toLpInfty_apply]
    exact norm_sub_norm_le e (x.val.1 n)
  rw [dist_eq_norm] at hy; linarith

/-- When {lean}`E` is nontrivial, $`(C_0(\mathbb{N}, E), \mathcal{l}^{\infty}(\mathbb{N}, E))` is
not regular. -/
theorem not_isRegular_c0LpInfty [Nontrivial E] : ¬ (c0LpInfty 𝕜 E).IsRegular :=
  fun h => not_denseRange_c0LpInfty_interSnd 𝕜 E h.denseRange_interSnd

/-- Over {name}`RCLike` scalars and for nontrivial {lean}`E`, restriction from
$`(\mathcal{l}^{\infty}(\mathbb{N}, E))^*` to
$`(C_0(\mathbb{N}, E) \cap \mathcal{l}^{\infty}(\mathbb{N}, E))^*` is not injective. -/
theorem not_injective_precomp_c0LpInfty_interSnd {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [Nontrivial E] : ¬ Function.Injective
      (ContinuousLinearMap.precomp 𝕜 (c0LpInfty 𝕜 E).interSnd :
        StrongDual 𝕜 (lp (fun _ : ℕ ↦ E) ∞) →L[𝕜] StrongDual 𝕜 (c0LpInfty 𝕜 E).inter) :=
  mt (ContinuousLinearMap.injective_precomp_iff_denseRange _).1
    (not_denseRange_c0LpInfty_interSnd 𝕜 E)

end TauCeti.CompatibleCouple
