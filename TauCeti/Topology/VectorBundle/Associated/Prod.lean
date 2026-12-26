/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Associated.Basic
public import TauCeti.Topology.FiberBundle.Associated.Prod
public import Mathlib.Topology.Algebra.Module.Equiv.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# Direct sums of associated vector bundles

Let $`P \to B` be a principal $`G`-bundle and let $`G` act continuously and linearly on two normed
spaces $`F_1` and $`F_2`. The bundle associated with the direct sum $`F_1 \times F_2` of the two
representations is the direct sum of the two associated vector bundles:

$`P \times_G (F_1 \times F_2) \cong (P \times_G F_1) \oplus (P \times_G F_2)`,
$`[p, (v, w)] \mapsto ([p, v], [p, w])`.

The underlying fibre bijections and the homeomorphism of total spaces are
{name}`TauCeti.AssociatedBundle.prodEquiv` and {name}`TauCeti.AssociatedBundle.prodHomeomorph`. This
file records that the fibre maps are continuous linear equivalences
({forward}`TauCeti.AssociatedBundle.prodContinuousLinearEquiv`), so that the comparison is an
isomorphism of vector bundles. Linear invariants of vector bundles, such as Euler classes, of the
bundle associated with a direct sum of representations can then be computed from the summands.

## Main definitions

* {forward}`TauCeti.AssociatedBundle.prodContinuousLinearEquiv`: the fibrewise continuous linear
  equivalence $`P \times_G (F_1 \times F_2) \simeq (P \times_G F_1) \times (P \times_G F_2)`.

## Main results

* {forward}`TauCeti.AssociatedBundle.prodContinuousLinearEquiv_mk`:
  $`[p, (v, w)] \mapsto ([p, v], [p, w])` in every principal frame $`p`.
* {forward}`TauCeti.AssociatedBundle.continuous_prodContinuousLinearEquiv`: the fibre maps are
  continuous on total spaces, into the fibrewise direct sum
  $`(P \times_G F_1) \times^{\mathrm{b}} (P \times_G F_2)`.

## References

* I. Kolář, P. W. Michor, J. Slovák, _Natural Operations in Differential Geometry_,
  Springer, 1993, §10.7.
-/

public section

noncomputable section

open Bundle

namespace TauCeti.AssociatedBundle

variable {𝕜 B G F₁ F₂ : Type*} [NontriviallyNormedField 𝕜]
  [TopologicalSpace B] [Group G] [TopologicalSpace G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  [DistribMulAction G F₁] [SMulCommClass G 𝕜 F₁] [ContinuousSMul G F₁]
  [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
  [DistribMulAction G F₂] [SMulCommClass G 𝕜 F₂] [ContinuousSMul G F₂]

variable (𝕜) in
/-- *The bundle associated with a direct sum is the direct sum of the associated bundles*: the
fibrewise continuous linear equivalence
$`P \times_G (F_1 \times F_2) \simeq (P \times_G F_1) \times (P \times_G F_2)`, which reads
$`[p, (v, w)] \mapsto ([p, v], [p, w])` in every principal frame $`p`
({forward}`TauCeti.AssociatedBundle.prodContinuousLinearEquiv_mk`). Its underlying bijection is
{name}`TauCeti.AssociatedBundle.prodEquiv`
({forward}`TauCeti.AssociatedBundle.coe_prodContinuousLinearEquiv`). -/
def prodContinuousLinearEquiv (b : B) :
    AssociatedBundle G P (F₁ × F₂) b ≃L[𝕜]
      AssociatedBundle G P F₁ b × AssociatedBundle G P F₂ b :=
  -- Linearity and continuity are read in one frame, where the map is the identity of `F₁ × F₂`.
  let p := (FiberBundle.homeomorphAt G P b).symm 1
  (mkContinuousLinearEquiv 𝕜 G (F := F₁ × F₂) p).symm.trans
    ((mkContinuousLinearEquiv 𝕜 G (F := F₁) p).prodCongr
      (mkContinuousLinearEquiv 𝕜 G (F := F₂) p))

/-- *The direct-sum comparison in a frame*: $`[p, (v, w)] \mapsto ([p, v], [p, w])` for every point
{lean}`p` of the principal fibre. -/
@[simp]
theorem prodContinuousLinearEquiv_mk {b : B} (p : P b) (v : F₁) (w : F₂) :
    prodContinuousLinearEquiv 𝕜 b (mk G p (v, w)) = (mk G p v, mk G p w) := by
  rw [prodContinuousLinearEquiv, ContinuousLinearEquiv.trans_apply,
    mkContinuousLinearEquiv_symm_apply_mk, ContinuousLinearEquiv.prodCongr_apply,
    Prod.smul_fst, Prod.smul_snd, mkContinuousLinearEquiv_apply, mkContinuousLinearEquiv_apply,
    ← mk_smul, ← mk_smul, PrincipalBundle.smul_division]

/-- The fibre maps of the direct-sum comparison are the bijections
{name}`TauCeti.AssociatedBundle.prodEquiv`. -/
theorem coe_prodContinuousLinearEquiv (b : B) :
    ⇑(prodContinuousLinearEquiv 𝕜 (G := G) (P := P) (F₁ := F₁) (F₂ := F₂) b) = prodEquiv b :=
  funext fun x ↦ by
    obtain ⟨p, ⟨v, w⟩, rfl⟩ := exists_mk x
    rw [prodContinuousLinearEquiv_mk, prodEquiv_mk]

/-- *The inverse direct-sum comparison in a frame*: $`([p, v], [p, w]) \mapsto [p, (v, w)]`. -/
@[simp]
theorem prodContinuousLinearEquiv_symm_mk {b : B} (p : P b) (v : F₁) (w : F₂) :
    (prodContinuousLinearEquiv 𝕜 b).symm (mk G p v, mk G p w) = mk G p (v, w) := by
  rw [ContinuousLinearEquiv.symm_apply_eq, prodContinuousLinearEquiv_mk]

/-- *The direct-sum comparison is continuous* on total spaces: it is the homeomorphism
{name}`TauCeti.AssociatedBundle.prodHomeomorph` onto the fibrewise direct sum. -/
theorem continuous_prodContinuousLinearEquiv :
    Continuous fun v : TotalSpace (F₁ × F₂) (AssociatedBundle G P (F₁ × F₂)) ↦
      TotalSpace.mk' (F₁ × F₂) (E := AssociatedBundle G P F₁ ×ᵇ AssociatedBundle G P F₂)
        v.proj (prodContinuousLinearEquiv 𝕜 v.proj v.snd) :=
  (prodHomeomorph G P F₁ F₂).continuous.congr fun v ↦ by
    rw [coe_prodContinuousLinearEquiv]
    exact prodHomeomorph_apply v.snd

/-- *The inverse direct-sum comparison is continuous* on total spaces. -/
theorem continuous_prodContinuousLinearEquiv_symm :
    Continuous fun v : TotalSpace (F₁ × F₂) (AssociatedBundle G P F₁ ×ᵇ AssociatedBundle G P F₂) ↦
      TotalSpace.mk' (F₁ × F₂) (E := AssociatedBundle G P (F₁ × F₂))
        v.proj ((prodContinuousLinearEquiv 𝕜 v.proj).symm v.snd) := by
  refine (prodHomeomorph G P F₁ F₂).symm.continuous.congr fun v ↦ ?_
  rw [prodHomeomorph_symm_apply]
  congr 1
  rw [ContinuousLinearEquiv.eq_symm_apply, coe_prodContinuousLinearEquiv, Equiv.apply_symm_apply]

end TauCeti.AssociatedBundle
