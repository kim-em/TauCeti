/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Order.Basic
public import Mathlib.Algebra.Order.Field.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Rescaling and shearing the filter $`\mathcal{N}(x) \times^{s} \mathcal{N}_{>}(0)`

The filter $`\mathcal{N}(x) \times^{s} \mathcal{N}_{>}(0)` on $`E \times R`, of points $`y` near
$`x` together with small positive times $`t`, is the filter of difference quotients
$`(f (y + t \cdot v) - f y) / t` along a direction $`v`. Two families of changes of variables
preserve it: rescaling the time, $`(y, t) \mapsto (y, b \cdot t)` with $`b > 0`, and shearing the
point along a direction, $`(y, t) \mapsto (y + t \cdot a, t)`.

## Main results

* {forward}`TauCeti.map_const_mul_snd_nhds_prod_nhdsGT`: rescaling the time by $`b > 0` preserves
  the filter.
* {forward}`TauCeti.map_add_smul_fst_nhds_prod_nhdsGT`: shearing the point by $`t \cdot a` preserves
  the filter.
-/

public section

open Filter Topology Set

namespace TauCeti

section Rescale

variable {E 𝕜 : Type*} [TopologicalSpace E] [TopologicalSpace 𝕜]

/-- Rescaling the time, $`(y, t) \mapsto (y, b \cdot t)` with $`b > 0`, sends the filter
{lean}`𝓝 x ×ˢ 𝓝[>] 0` into itself. -/
theorem tendsto_const_mul_snd_nhds_prod_nhdsGT [Semiring 𝕜] [PartialOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [ContinuousMul 𝕜] (x : E) {b : 𝕜} (hb : 0 < b) :
    Tendsto (fun p : E × 𝕜 => (p.1, b * p.2)) (𝓝 x ×ˢ 𝓝[>] 0) (𝓝 x ×ˢ 𝓝[>] 0) := by
  have h0 : Tendsto (fun p : E × 𝕜 => p.2) (𝓝 x ×ˢ 𝓝[>] 0) (𝓝[>] 0) := tendsto_snd
  refine tendsto_fst.prodMk (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
  · simpa using (h0.mono_right nhdsWithin_le_nhds).const_mul b
  · exact (h0.eventually self_mem_nhdsWithin).mono fun p hp => mul_pos hb hp

/-- Rescaling the time, $`(y, t) \mapsto (y, b \cdot t)` with $`b > 0`, preserves the filter
{lean}`𝓝 x ×ˢ 𝓝[>] 0`. -/
theorem map_const_mul_snd_nhds_prod_nhdsGT [Semifield 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [ContinuousMul 𝕜] (x : E) {b : 𝕜} (hb : 0 < b) :
    map (fun p : E × 𝕜 => (p.1, b * p.2)) (𝓝 x ×ˢ 𝓝[>] 0) = 𝓝 x ×ˢ 𝓝[>] 0 :=
  map_eq_of_inverse (fun p : E × 𝕜 => (p.1, b⁻¹ * p.2))
    (funext fun p => Prod.ext rfl (mul_inv_cancel_left₀ hb.ne' p.2))
    (tendsto_const_mul_snd_nhds_prod_nhdsGT x hb)
    (tendsto_const_mul_snd_nhds_prod_nhdsGT x (inv_pos.2 hb))

end Rescale

section Shear

variable {E R : Type*} [Semiring R] [Preorder R] [TopologicalSpace R] [AddCommGroup E]
  [TopologicalSpace E] [ContinuousAdd E] [Module R E] [ContinuousSMul R E]

/-- Shearing the point along {lean}`a`, $`(y, t) \mapsto (y + t \cdot a, t)`, sends the filter
{lean}`𝓝 x ×ˢ 𝓝[>] 0` into itself. -/
theorem tendsto_add_smul_fst_nhds_prod_nhdsGT (x a : E) :
    Tendsto (fun p : E × R => (p.1 + p.2 • a, p.2)) (𝓝 x ×ˢ 𝓝[>] 0) (𝓝 x ×ˢ 𝓝[>] 0) := by
  have h0 : Tendsto (fun p : E × R => p.2) (𝓝 x ×ˢ 𝓝[>] 0) (𝓝 0) :=
    tendsto_snd.mono_right nhdsWithin_le_nhds
  refine Tendsto.prodMk ?_ tendsto_snd
  simpa using tendsto_fst.add (h0.smul_const a)

/-- Shearing the point along {lean}`a`, $`(y, t) \mapsto (y + t \cdot a, t)`, preserves the filter
{lean}`𝓝 x ×ˢ 𝓝[>] 0`. -/
theorem map_add_smul_fst_nhds_prod_nhdsGT (x a : E) :
    map (fun p : E × R => (p.1 + p.2 • a, p.2)) (𝓝 x ×ˢ 𝓝[>] 0) = 𝓝 x ×ˢ 𝓝[>] 0 :=
  map_eq_of_inverse (fun p : E × R => (p.1 + p.2 • -a, p.2))
    (funext fun p => Prod.ext (by simp) rfl)
    (tendsto_add_smul_fst_nhds_prod_nhdsGT x a) (tendsto_add_smul_fst_nhds_prod_nhdsGT x (-a))

end Shear

end TauCeti
