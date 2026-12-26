/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Biproduct
public import Mathlib.Topology.FiberBundle.Constructions
import scripts.DocRoles

set_option doc.verso true

/-!
# Whitney sums of variable-rank bundle atlases as fibrewise products

{name}`TauCeti.FiniteRankAtlas.whitneySum` $`A` $`D` (in
{module}`TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Biproduct`) is the Whitney sum of two
variable-rank atlases, with rank $`\operatorname{rank}(A) + \operatorname{rank}(D)`, a locally
constant function from $`X` to $`\mathbb{N}`.

{forward (full := TauCeti.FiniteRankAtlas.whitneySumTotalSpaceHomeomorph)}`whitneySumTotalSpaceHomeomorph`
identifies {name}`Bundle.TotalSpace` over {name}`Unit` of the fibres
{name}`TauCeti.FiniteRankAtlas.Fiber` of {name}`TauCeti.FiniteRankAtlas.whitneySum` $`A` $`D` with
the fibrewise-product {name}`Bundle.TotalSpace`
$`\operatorname{TotalSpace}(\operatorname{Unit} \times \operatorname{Unit}, \operatorname{Fiber}(A) \times^b \operatorname{Fiber}(D))`
equipped with {name}`FiberBundle.Prod.topologicalSpace`, over the identity of $`X` and by
{forward (full := TauCeti.FiniteRankAtlas.whitneySumFiberEquiv)}`whitneySumFiberEquiv`
({name}`TauCeti.splitCoords`) on every fibre. This yields the two-component continuity
characterization
{forward (full := TauCeti.FiniteRankAtlas.continuous_whitneySum_iff)}`continuous_whitneySum_iff`. No
compactness, separation, nonemptiness, bounded-rank, or scalar-completeness hypothesis is required.

The fibrewise-product ($`\times^b`) comparison parallels the constant-rank development for
{name}`TauCeti.FiniteRankBundleCore` in
{module}`TauCeti.Topology.VectorBundle.FiniteRank.Biproduct`, lifting coordinate splitting along
{name}`TauCeti.splitCoords` and Mathlib's {name}`FiberBundle.Prod.topologicalSpace` to variable-rank
atlases.

## References

* M. F. Atiyah, _K-Theory_, §1.1–1.2.
* J. W. Milnor, J. D. Stasheff, _Characteristic Classes_, §3.
-/

public section

open Bundle

namespace TauCeti.FiniteRankAtlas

universe u v

variable {𝕜 : Type v} [NontriviallyNormedField 𝕜]
  {X : Type u} [TopologicalSpace X]

/-- The continuous linear equivalence splitting each coordinate fibre of {lean}`whitneySum A D` into
the product of the fibres of {lean}`A` and {lean}`D`. -/
def whitneySumFiberEquiv (A D : FiniteRankAtlas 𝕜 X) (x : X) :
    (whitneySum A D).Fiber x ≃L[𝕜] (A.Fiber ×ᵇ D.Fiber) x :=
  splitCoords (𝕜 := 𝕜) (A.rank x) (D.rank x)

theorem whitneySumFiberEquiv_apply (A D : FiniteRankAtlas 𝕜 X) (x : X)
    (v : (whitneySum A D).Fiber x) :
    whitneySumFiberEquiv A D x v = splitCoords (𝕜 := 𝕜) (A.rank x) (D.rank x) v := (rfl)

theorem whitneySumFiberEquiv_symm_apply (A D : FiniteRankAtlas 𝕜 X) (x : X)
    (w : (A.Fiber ×ᵇ D.Fiber) x) :
    (whitneySumFiberEquiv A D x).symm w =
      (splitCoords (𝕜 := 𝕜) (A.rank x) (D.rank x)).symm w := (rfl)

/-- The reconstructed total space {lean}`TotalSpace Unit (whitneySum A D).Fiber` is homeomorphic to
the fibrewise-product total space {lean}`TotalSpace (Unit × Unit) (A.Fiber ×ᵇ D.Fiber)` equipped
with {name}`FiberBundle.Prod.topologicalSpace`, over the identity of {lean}`X` and by
{name}`whitneySumFiberEquiv` on each fibre. -/
def whitneySumTotalSpaceHomeomorph (A D : FiniteRankAtlas 𝕜 X) :
    TotalSpace Unit (whitneySum A D).Fiber ≃ₜ
      TotalSpace (Unit × Unit) (A.Fiber ×ᵇ D.Fiber) where
  toFun p := ⟨p.proj, whitneySumFiberEquiv A D p.proj p.snd⟩
  invFun p := ⟨p.proj, (whitneySumFiberEquiv A D p.proj).symm p.snd⟩
  left_inv p := by
    rcases p with ⟨x, v⟩
    exact congrArg (TotalSpace.mk' Unit x) ((whitneySumFiberEquiv A D x).symm_apply_apply v)
  right_inv p := by
    rcases p with ⟨x, w⟩
    exact congrArg (TotalSpace.mk' (Unit × Unit) x)
      ((whitneySumFiberEquiv A D x).apply_symm_apply w)
  continuous_toFun := by
    rw [(FiberBundle.Prod.isInducing_diag Unit A.Fiber Unit D.Fiber).continuous_iff]
    have h := (continuous_mk_whitneySum_iff (A := A) (D := D) (b := TotalSpace.proj)
      (s := fun p : TotalSpace Unit (whitneySum A D).Fiber => p.snd)).1 continuous_id
    exact h.1.prodMk h.2
  continuous_invFun := by
    have hdiag := (FiberBundle.Prod.isInducing_diag Unit A.Fiber Unit D.Fiber).continuous
    refine (continuous_mk_whitneySum_iff (A := A) (D := D) (b := TotalSpace.proj)
      (s := fun p : TotalSpace (Unit × Unit) (A.Fiber ×ᵇ D.Fiber) =>
        (whitneySumFiberEquiv A D p.proj).symm p.snd)).2 ⟨?_, ?_⟩
    · refine hdiag.fst.congr fun p => ?_
      exact congrArg (TotalSpace.mk' Unit p.proj)
        (congrArg Prod.fst ((whitneySumFiberEquiv A D p.proj).apply_symm_apply p.snd)).symm
    · refine hdiag.snd.congr fun p => ?_
      exact congrArg (TotalSpace.mk' Unit p.proj)
        (congrArg Prod.snd ((whitneySumFiberEquiv A D p.proj).apply_symm_apply p.snd)).symm

@[simp] theorem whitneySumTotalSpaceHomeomorph_apply (A D : FiniteRankAtlas 𝕜 X)
    (p : TotalSpace Unit (whitneySum A D).Fiber) :
    whitneySumTotalSpaceHomeomorph A D p = ⟨p.proj, whitneySumFiberEquiv A D p.proj p.snd⟩ := (rfl)

@[simp] theorem whitneySumTotalSpaceHomeomorph_symm_apply (A D : FiniteRankAtlas 𝕜 X)
    (p : TotalSpace (Unit × Unit) (A.Fiber ×ᵇ D.Fiber)) :
    (whitneySumTotalSpaceHomeomorph A D).symm p =
      ⟨p.proj, (whitneySumFiberEquiv A D p.proj).symm p.snd⟩ := (rfl)

/-- A map into {lean}`TotalSpace Unit (whitneySum A D).Fiber` is continuous if and only if its two
coordinate-block projections into {lean}`TotalSpace Unit A.Fiber` and
{lean}`TotalSpace Unit D.Fiber` are continuous. -/
theorem continuous_whitneySum_iff {Y : Type*} [TopologicalSpace Y] {A D : FiniteRankAtlas 𝕜 X}
    {f : Y → TotalSpace Unit (whitneySum A D).Fiber} :
    Continuous f ↔
      Continuous (fun y => (⟨(f y).proj, (whitneySumFiberEquiv A D (f y).proj (f y).snd).1⟩ :
        TotalSpace Unit A.Fiber)) ∧
      Continuous (fun y => (⟨(f y).proj, (whitneySumFiberEquiv A D (f y).proj (f y).snd).2⟩ :
        TotalSpace Unit D.Fiber)) := by
  rw [← (whitneySumTotalSpaceHomeomorph A D).comp_continuous_iff,
    (FiberBundle.Prod.isInducing_diag Unit A.Fiber Unit D.Fiber).continuous_iff]
  exact continuous_prodMk

end TauCeti.FiniteRankAtlas
