/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HyperbolicSet.Uniqueness
public import TauCeti.Topology.VectorBundle.ClosedComplementRank
import TauCeti.Geometry.Manifold.Riemannian.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The stable and unstable bundles of a hyperbolic set are closed

Let $`\Lambda` be a closed set carrying a hyperbolic splitting $`E^s \oplus E^u` of a $`C^1`
diffeomorphism $`f`, with constants $`C` and $`\lambda`, for a continuous Riemannian metric. The set
of tangent vectors $`v` with base point $`x \in \Lambda` and $`v \in E^s_x` is closed in the total
space of the tangent bundle ({forward}`TauCeti.HyperbolicSplitting.isClosed_stableBundle`), and
likewise for $`E^u` when also $`f^{-1}(\Lambda) \subseteq \Lambda`, which holds for a hyperbolic set
({forward}`TauCeti.HyperbolicSplitting.isClosed_unstableBundle`). The same holds for the
corresponding subsets of the part of the tangent bundle over $`\Lambda`
({forward}`TauCeti.HyperbolicSplitting.isClosed_setOf_snd_mem_stable`,
{forward}`TauCeti.HyperbolicSplitting.isClosed_setOf_snd_mem_unstable`).

The proof identifies the stable bundle with the set of vectors $`v` over $`\Lambda` satisfying
$`|D(f^n)\, v| \le C\lambda^n |v|` for every $`n`: these vectors have bounded forward derivative
orbit, so they are stable by the characterisation of the stable subspaces
({name}`TauCeti.HyperbolicSplitting.mem_stable_iff_exists_bound_norm_mfderiv_iterate`). Each of
these inequalities defines a closed set, since the tangent map of the $`C^1` map $`f^n` and the norm
of the continuous metric are continuous on the total space. The unstable case is the stable case of
$`f^{-1}`.

Closedness of the bundles is the input to the continuity of $`x \mapsto E^s_x` and
$`x \mapsto E^u_x` on $`\Lambda`.

## References

* A. Katok, B. Hasselblatt, _Introduction to the Modern Theory of Dynamical Systems_ (1995),
  §6.4.
-/

public section

noncomputable section

open Bundle Function Set
open scoped Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

namespace HyperbolicSplitting

variable {f : M ≃ₘ^1⟮I, I⟯ M} {Λ : Set M} (S : HyperbolicSplitting I f Λ)

/-- The stable bundle of a hyperbolic splitting: the tangent vectors $`v` with base point
$`x \in \Lambda` and $`v \in E^s_x`. -/
def stableBundle : Set (TangentBundle I M) :=
  subspaceFamilySet E S.stable

/-- The unstable bundle of a hyperbolic splitting: the tangent vectors $`v` with base point
$`x \in \Lambda` and $`v \in E^u_x`. -/
def unstableBundle : Set (TangentBundle I M) :=
  subspaceFamilySet E S.unstable

/-- The defining equation of the stable bundle: the union over {lean}`Λ` of the stable subspaces. -/
theorem stableBundle_eq_subspaceFamilySet : S.stableBundle = subspaceFamilySet E S.stable :=
  (rfl)

/-- The defining equation of the unstable bundle: the union over {lean}`Λ` of the unstable
subspaces. -/
theorem unstableBundle_eq_subspaceFamilySet :
    S.unstableBundle = subspaceFamilySet E S.unstable :=
  (rfl)

@[simp]
theorem mem_stableBundle {v : TangentBundle I M} :
    v ∈ S.stableBundle ↔ ∃ hx : v.proj ∈ Λ, v.snd ∈ S.stable ⟨v.proj, hx⟩ :=
  mem_subspaceFamilySet

@[simp]
theorem mem_unstableBundle {v : TangentBundle I M} :
    v ∈ S.unstableBundle ↔ ∃ hx : v.proj ∈ Λ, v.snd ∈ S.unstable ⟨v.proj, hx⟩ :=
  mem_subspaceFamilySet

/-- The unstable bundle of {lean}`f` is the stable bundle of the splitting of $`f^{-1}`. -/
@[simp]
theorem stableBundle_symm (hf : MapsTo f.symm Λ Λ) :
    (S.symm hf).stableBundle = S.unstableBundle := by
  ext
  rfl

/-- The stable bundle of {lean}`f` is the unstable bundle of the splitting of $`f^{-1}`. -/
@[simp]
theorem unstableBundle_symm (hf : MapsTo f.symm Λ Λ) :
    (S.symm hf).unstableBundle = S.stableBundle := by
  ext
  rfl

/-- The stable bundle is the set of tangent vectors over {lean}`Λ` satisfying the hyperbolicity
estimates $`|D(f^n)\, v| \le C\lambda^n |v|` for every $`n`. -/
theorem stableBundle_eq :
    S.stableBundle = TotalSpace.proj ⁻¹' Λ ∩ ⋂ n : ℕ,
      {v | ‖mfderiv I I (⇑f)^[n] v.proj v.snd‖ ≤ S.C * S.rate ^ n * ‖v.snd‖} := by
  ext v
  simp only [mem_stableBundle, mem_inter_iff, mem_preimage, mem_iInter, mem_ofPred_eq]
  refine ⟨fun ⟨hx, hv⟩ ↦ ⟨hx, fun n ↦ S.norm_stable_le ⟨v.proj, hx⟩ n v.snd hv⟩,
    fun ⟨hx, hv⟩ ↦ ⟨hx, ?_⟩⟩
  exact (S.mem_stable_iff_exists_bound_norm_mfderiv_iterate ⟨v.proj, hx⟩ v.snd).2
    ⟨S.C * ‖v.snd‖, fun n ↦ (hv n).trans (S.C_mul_rate_pow_mul_le n (norm_nonneg _))⟩

variable [IsManifold I 1 M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- *The stable bundle is closed.* Over a closed set {lean}`Λ`, the tangent vectors $`v` with base
point $`x \in \Lambda` and $`v \in E^s_x` form a closed subset of the tangent bundle. -/
theorem isClosed_stableBundle (hΛ : IsClosed Λ) : IsClosed S.stableBundle := by
  rw [stableBundle_eq]
  refine (hΛ.preimage (FiberBundle.continuous_proj E _)).inter (isClosed_iInter fun n ↦ ?_)
  rw [← Diffeomorph.coe_pow]
  exact (f ^ n).contMDiff.isClosed_setOf_norm_mfderiv_le le_rfl _

/-- *The unstable bundle is closed.* Over a closed set {lean}`Λ` with
$`f^{-1}(\Lambda) \subseteq \Lambda`, the tangent vectors $`v` with base point $`x \in \Lambda` and
$`v \in E^u_x` form a closed subset of the tangent bundle. -/
theorem isClosed_unstableBundle (hΛ : IsClosed Λ) (hf : MapsTo f.symm Λ Λ) :
    IsClosed S.unstableBundle := by
  rw [← S.stableBundle_symm hf]
  exact (S.symm hf).isClosed_stableBundle hΛ

/-- Over a closed set {lean}`Λ`, the vectors $`v \in E^s_x` form a closed subset of the part of the
tangent bundle over {lean}`Λ`. -/
theorem isClosed_setOf_snd_mem_stable (hΛ : IsClosed Λ) :
    IsClosed {v : {v : TangentBundle I M // v.proj ∈ Λ} |
      v.val.snd ∈ S.stable ⟨v.val.proj, v.property⟩} := by
  convert (S.isClosed_stableBundle hΛ).preimage continuous_subtypeVal using 1
  exact Set.ext fun v ↦ (S.mem_stableBundle.trans ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨v.property, h⟩⟩).symm

/-- Over a closed set {lean}`Λ` with $`f^{-1}(\Lambda) \subseteq \Lambda`, the vectors
$`v \in E^u_x` form a closed subset of the part of the tangent bundle over {lean}`Λ`. -/
theorem isClosed_setOf_snd_mem_unstable (hΛ : IsClosed Λ) (hf : MapsTo f.symm Λ Λ) :
    IsClosed {v : {v : TangentBundle I M // v.proj ∈ Λ} |
      v.val.snd ∈ S.unstable ⟨v.val.proj, v.property⟩} :=
  (S.symm hf).isClosed_setOf_snd_mem_stable hΛ

end HyperbolicSplitting

variable [IsManifold I 1 M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- The stable bundle of a hyperbolic set of a diffeomorphism on a Hausdorff manifold is
closed. -/
theorem IsHyperbolicSet.isClosed_stableBundle [T2Space M] {f : M ≃ₘ^1⟮I, I⟯ M} {Λ : Set M}
    (h : IsHyperbolicSet I f Λ) (S : HyperbolicSplitting I f Λ) : IsClosed S.stableBundle :=
  S.isClosed_stableBundle h.isCompact.isClosed

/-- The unstable bundle of a hyperbolic set of a diffeomorphism on a Hausdorff manifold is
closed. -/
theorem IsHyperbolicSet.isClosed_unstableBundle [T2Space M] {f : M ≃ₘ^1⟮I, I⟯ M} {Λ : Set M}
    (h : IsHyperbolicSet I f Λ) (S : HyperbolicSplitting I f Λ) : IsClosed S.unstableBundle :=
  S.isClosed_unstableBundle h.isCompact.isClosed h.mapsTo_symm

end TauCeti
