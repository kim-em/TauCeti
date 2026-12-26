/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Associated.Basic
public import TauCeti.Topology.FiberBundle.Associated.BaseMap
import scripts.DocRoles

set_option doc.verso true

/-!
# Linear maps of associated vector bundles over a map of bases

Let $`P \to B` and $`Q \to B'` be principal $`G`-bundles and let $`\varphi` be a map of principal
bundles over a continuous map $`f : B \to B'`: for each $`b`, a map $`\varphi(b) : P(b) \to Q(f(b))`
commuting with the right action of $`G`. For a continuous linear action of $`G` on a normed space
$`F`, the fibrewise bijections $`(P \times_G F)_b \simeq (Q \times_G F)_{f(b)}`,
$`[p, v] \mapsto [\varphi b p, v]` ({name}`TauCeti.AssociatedBundle.baseMapEquiv`), are continuous
linear equivalences ({forward}`TauCeti.AssociatedBundle.baseMapContinuousLinearEquiv`): in the
frames $`p` and $`\varphi b p` both fibres are identified with $`F`, and the map is the identity of
$`F`. With the continuity of the induced map of total spaces
({name}`TauCeti.AssociatedBundle.continuous_totalSpaceBaseMap`), this identifies $`P \times_G F`
with the pullback of $`Q \times_G F` along $`f` as vector bundles, so that linear invariants of
$`P \times_G F`, such as Euler classes, are pulled back from those of $`Q \times_G F`.

## Main definitions

* {forward}`TauCeti.AssociatedBundle.baseMapContinuousLinearEquiv`: the fibrewise continuous linear
  equivalence $`(P \times_G F)_b \simeq (Q \times_G F)_{f(b)}`, $`[p, v] \mapsto [\varphi b p, v]`.

## Main results

* {forward}`TauCeti.AssociatedBundle.coe_baseMapContinuousLinearEquiv`: its underlying bijection is
  {name}`TauCeti.AssociatedBundle.baseMapEquiv`.
* {forward}`TauCeti.AssociatedBundle.continuous_baseMapContinuousLinearEquiv`: it is continuous on
  total spaces when $`\varphi` is.

## References

* I. Kolář, P. W. Michor, J. Slovák, _Natural Operations in Differential Geometry_, Springer,
  1993, §10.7.
-/

public section

noncomputable section

open Bundle MulOpposite

namespace TauCeti.AssociatedBundle

variable {𝕜 G B B' F : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace B]
  [TopologicalSpace B'] [Group G] [TopologicalSpace G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  {Q : B' → Type*} [TopologicalSpace (TotalSpace G Q)] [∀ b, TopologicalSpace (Q b)]
  [FiberBundle G Q] [∀ b, MulAction Gᵐᵒᵖ (Q b)] [PrincipalBundle G Q]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [DistribMulAction G F] [SMulCommClass G 𝕜 F] [ContinuousSMul G F]
  (f : C(B, B')) (φ : ∀ b, P b → Q (f b))
  (hφ : ∀ b (p : P b) (g : G), φ b (op g • p) = op g • φ b p)

variable (𝕜) in
/-- *The linear map of associated fibres induced by a map of principal bundles.* A map {lean}`φ` of
principal {lean}`G`-bundles $`P \to Q` over a continuous map $`f : B \to B'` induces the fibrewise
continuous linear equivalence $`(P \times_G F)_b \simeq (Q \times_G F)_{f(b)}`, which reads
$`[p, v] \mapsto [\varphi b p, v]` in every principal frame $`p`
({forward}`TauCeti.AssociatedBundle.baseMapContinuousLinearEquiv_mk`). Its underlying bijection is
{name}`TauCeti.AssociatedBundle.baseMapEquiv`
({forward}`TauCeti.AssociatedBundle.coe_baseMapContinuousLinearEquiv`). -/
def baseMapContinuousLinearEquiv (_hφ : ∀ b (p : P b) (g : G), φ b (op g • p) = op g • φ b p)
    (b : B) : AssociatedBundle G P F b ≃L[𝕜] AssociatedBundle G Q F (f b) :=
  -- In the frames `p` and `φ b p` the map is the identity of `F`.
  let p := (FiberBundle.homeomorphAt G P b).symm 1
  (mkContinuousLinearEquiv 𝕜 G (F := F) p).symm.trans (mkContinuousLinearEquiv 𝕜 G (φ b p))

/-- *The induced linear map in a frame*: $`[p, v] \mapsto [\varphi b p, v]` for every point
{lean}`p` of the principal fibre. -/
@[simp]
theorem baseMapContinuousLinearEquiv_mk {b : B} (p : P b) (v : F) :
    baseMapContinuousLinearEquiv 𝕜 f φ hφ b (mk G p v) = mk G (φ b p) v := by
  rw [baseMapContinuousLinearEquiv, ContinuousLinearEquiv.trans_apply,
    mkContinuousLinearEquiv_symm_apply_mk, mkContinuousLinearEquiv_apply, ← mk_smul, ← hφ,
    PrincipalBundle.smul_division]

/-- *The inverse induced linear map in a frame*: $`[\varphi b p, v] \mapsto [p, v]`. -/
@[simp]
theorem baseMapContinuousLinearEquiv_symm_mk {b : B} (p : P b) (v : F) :
    (baseMapContinuousLinearEquiv 𝕜 f φ hφ b).symm (mk G (φ b p) v) = mk G p v := by
  rw [ContinuousLinearEquiv.symm_apply_eq, baseMapContinuousLinearEquiv_mk]

/-- The underlying bijection of the induced linear map is
{name}`TauCeti.AssociatedBundle.baseMapEquiv`.
-/
theorem coe_baseMapContinuousLinearEquiv (b : B) :
    ⇑(baseMapContinuousLinearEquiv 𝕜 f φ hφ (F := F) b) = baseMapEquiv f φ hφ b :=
  funext fun x ↦ by
    obtain ⟨p, v, rfl⟩ := exists_mk x
    rw [baseMapContinuousLinearEquiv_mk, baseMapEquiv_mk]

/-- *The induced linear map is continuous* on total spaces when {lean}`φ` is: it is the map
{name}`TauCeti.AssociatedBundle.totalSpaceBaseMap`. -/
theorem continuous_baseMapContinuousLinearEquiv
    (hφc : Continuous fun x : TotalSpace G P ↦ TotalSpace.mk' G (f x.proj) (φ x.proj x.snd)) :
    Continuous fun v : TotalSpace F (AssociatedBundle G P F) ↦
      TotalSpace.mk' F (f v.proj) (baseMapContinuousLinearEquiv 𝕜 f φ hφ v.proj v.snd) :=
  (continuous_totalSpaceBaseMap (F := F) hφ hφc).congr fun v ↦ by
    rw [coe_baseMapContinuousLinearEquiv, totalSpaceBaseMap_def]

end TauCeti.AssociatedBundle
