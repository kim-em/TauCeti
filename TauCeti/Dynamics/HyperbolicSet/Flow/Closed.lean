/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HyperbolicSet.Flow.TimeChange
public import TauCeti.Dynamics.HyperbolicSet.Flow.Uniqueness
import TauCeti.Geometry.Manifold.Riemannian.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The stable and unstable bundles of a hyperbolic set of a flow are closed

Let $`\Lambda` be a closed hyperbolic set of a $`C^1` flow $`g`, with a hyperbolic splitting
$`E^s \oplus \mathbb{R}X \oplus E^u` with constants $`C` and $`\kappa`, for a continuous Riemannian
metric. The set of tangent vectors $`v` with base point $`x \in \Lambda` and $`v \in E^s_x` is
closed in the total space of the tangent bundle
({forward}`TauCeti.FlowHyperbolicSplitting.isClosed_stableBundle`), and likewise for $`E^u`
({forward}`TauCeti.FlowHyperbolicSplitting.isClosed_unstableBundle`). On a Hausdorff manifold the
closedness of $`\Lambda` follows from its compactness
({forward}`TauCeti.IsFlowHyperbolicSet.isClosed_stableBundle`,
{forward}`TauCeti.IsFlowHyperbolicSet.isClosed_unstableBundle`).

The proof identifies the stable bundle with the set of vectors $`v` over $`\Lambda` satisfying
$`|Dg^t v| \le C e^{-\kappa t} |v|` for every $`t \ge 0`. These inequalities force
$`|Dg^t v| \to 0`, so such vectors are stable by the characterisation of the stable subspaces
({name}`TauCeti.FlowHyperbolicSplitting.mem_stable_iff_tendsto_norm_mfderiv`). Each inequality
defines a closed set, since the tangent map of the $`C^1` map $`g^t` and the norm of the continuous
metric are continuous on the total space. The unstable case is the stable case of the reversed flow.

Closedness of the bundles is the input to the continuity of $`x \mapsto E^s_x` and
$`x \mapsto E^u_x` on $`\Lambda`.

## References

* A. Katok, B. Hasselblatt, _Introduction to the Modern Theory of Dynamical Systems_ (1995),
  §6.4.
-/

public section

noncomputable section

open Bundle Filter Set
open scoped Manifold Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

namespace FlowHyperbolicSplitting

variable {g : Flow ℝ M} {Λ : Set M} (S : FlowHyperbolicSplitting I g Λ)

/-- The stable bundle of a hyperbolic splitting of a flow: the tangent vectors $`v` with base
point $`x \in \Lambda` and $`v \in E^s_x`. -/
def stableBundle : Set (TangentBundle I M) :=
  {v | v.proj ∈ Λ ∧ v.snd ∈ S.stable v.proj}

/-- The unstable bundle of a hyperbolic splitting of a flow: the tangent vectors $`v` with base
point $`x \in \Lambda` and $`v \in E^u_x`. -/
def unstableBundle : Set (TangentBundle I M) :=
  {v | v.proj ∈ Λ ∧ v.snd ∈ S.unstable v.proj}

@[simp]
theorem mem_stableBundle {v : TangentBundle I M} :
    v ∈ S.stableBundle ↔ v.proj ∈ Λ ∧ v.snd ∈ S.stable v.proj :=
  Iff.rfl

@[simp]
theorem mem_unstableBundle {v : TangentBundle I M} :
    v ∈ S.unstableBundle ↔ v.proj ∈ Λ ∧ v.snd ∈ S.unstable v.proj :=
  Iff.rfl

/-- The unstable bundle of a flow is the stable bundle of the splitting of the reversed flow. -/
@[simp]
theorem stableBundle_reverse : S.reverse.stableBundle = S.unstableBundle := by
  ext
  rfl

/-- The stable bundle of a flow is the unstable bundle of the splitting of the reversed flow. -/
@[simp]
theorem unstableBundle_reverse : S.reverse.unstableBundle = S.stableBundle := by
  ext
  rfl

/-- The stable bundle of a hyperbolic set of a flow is the set of tangent vectors over {lean}`Λ`
satisfying the hyperbolicity estimates $`|Dg^t v| \le C e^{-\kappa t} |v|` for every $`t \ge 0`. -/
theorem stableBundle_eq (h : IsFlowHyperbolicSet I g Λ) :
    S.stableBundle = TotalSpace.proj ⁻¹' Λ ∩ ⋂ t : ℝ, ⋂ _ : 0 ≤ t,
      {v | ‖mfderiv I I (g t) v.proj v.snd‖ ≤ S.C * Real.exp (-(S.rate * t)) * ‖v.snd‖} := by
  ext v
  simp only [mem_stableBundle, mem_inter_iff, mem_preimage, mem_iInter, mem_ofPred_eq]
  refine ⟨fun ⟨hx, hv⟩ ↦ ⟨hx, fun t ht ↦ S.norm_stable_le v.proj hx t ht v.snd hv⟩,
    fun ⟨hx, hv⟩ ↦ ⟨hx, ?_⟩⟩
  exact (S.mem_stable_iff_tendsto_norm_mfderiv h hx v.snd).2
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      ((eventually_ge_atTop 0).mono fun t ht ↦ hv t ht) (S.tendsto_C_mul_exp_mul ‖v.snd‖))

/-- *The stable bundle of a closed hyperbolic set of a flow is closed.* Over a closed hyperbolic set
{lean}`Λ` of a flow, the tangent vectors $`v` with base point $`x \in \Lambda` and $`v \in E^s_x`
form a closed subset of the tangent bundle. -/
theorem isClosed_stableBundle (h : IsFlowHyperbolicSet I g Λ) (hΛ : IsClosed Λ) :
    IsClosed S.stableBundle := by
  rw [S.stableBundle_eq h]
  refine (hΛ.preimage (FiberBundle.continuous_proj E _)).inter
    (isClosed_iInter fun t ↦ isClosed_iInter fun _ ↦ ?_)
  exact (h.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)).isClosed_setOf_norm_mfderiv_le
    le_rfl _

/-- *The unstable bundle of a closed hyperbolic set of a flow is closed.* Over a closed hyperbolic
set {lean}`Λ` of a flow, the tangent vectors $`v` with base point $`x \in \Lambda` and
$`v \in E^u_x` form a closed subset of the tangent bundle. -/
theorem isClosed_unstableBundle (h : IsFlowHyperbolicSet I g Λ) (hΛ : IsClosed Λ) :
    IsClosed S.unstableBundle := by
  rw [← S.stableBundle_reverse]
  exact S.reverse.isClosed_stableBundle h.reverse hΛ

end FlowHyperbolicSplitting

/-- The stable bundle of a hyperbolic set of a flow on a Hausdorff manifold is closed. -/
theorem IsFlowHyperbolicSet.isClosed_stableBundle [T2Space M] {g : Flow ℝ M} {Λ : Set M}
    (h : IsFlowHyperbolicSet I g Λ) (S : FlowHyperbolicSplitting I g Λ) :
    IsClosed S.stableBundle :=
  S.isClosed_stableBundle h h.isCompact.isClosed

/-- The unstable bundle of a hyperbolic set of a flow on a Hausdorff manifold is closed. -/
theorem IsFlowHyperbolicSet.isClosed_unstableBundle [T2Space M] {g : Flow ℝ M} {Λ : Set M}
    (h : IsFlowHyperbolicSet I g Λ) (S : FlowHyperbolicSplitting I g Λ) :
    IsClosed S.unstableBundle :=
  S.isClosed_unstableBundle h h.isCompact.isClosed

end TauCeti
