/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Associated.Basic
public import TauCeti.Topology.FiberBundle.Associated.Pullback
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Invariant bilinear maps on associated vector bundles

Let $`P` be a principal $`G`-bundle and let $`G` act linearly on a normed space $`F`. A continuous
bilinear map $`\beta : F \times F \to W` which is invariant under $`G`,
$`\beta (g \cdot u) (g \cdot v) = \beta u v`, induces a continuous bilinear map on every fibre of
the associated vector bundle $`P \times_G F` ({forward}`TauCeti.AssociatedBundle.bilinMap`): in
every principal frame $`p` it reads

$`\beta_b ([p, u], [p, v]) = \beta (u, v)`

({forward}`TauCeti.AssociatedBundle.bilinMap_mk`). Invariance is exactly what makes this independent
of the frame, since $`[p \cdot g, u] = [p, g \cdot u]`. The main example is an
$`\operatorname{Ad}`-invariant bilinear form on the Lie algebra of the structure group, which
induces a fibre pairing on the adjoint bundle.

* Associated charts carry the fibre map to $`\beta`
  ({forward}`TauCeti.AssociatedBundle.bilinMap_trivializationAt`).
* The fibre map is nondegenerate exactly when $`\beta` is
  ({forward}`TauCeti.AssociatedBundle.separatingLeft_bilinMap_iff`,
  {forward}`TauCeti.AssociatedBundle.separatingRight_bilinMap_iff`,
  {forward}`TauCeti.AssociatedBundle.nondegenerate_bilinMap_iff`), and positive definite when
  $`\beta` is ({forward}`TauCeti.AssociatedBundle.bilinMap_self_pos`).
* It commutes with pullback along continuous maps of the base
  ({forward}`TauCeti.AssociatedBundle.bilinMap_pullbackEquiv`).

## References

* S. Kobayashi and K. Nomizu, _Foundations of Differential Geometry_, volume I, Chapter I, §5.
* I. Kolář, P. W. Michor, J. Slovák, _Natural Operations in Differential Geometry_, §10.7.
-/

public section

noncomputable section

open Bundle Set

namespace TauCeti.AssociatedBundle

variable {𝕜 B G F W : Type*} [NontriviallyNormedField 𝕜]
  [TopologicalSpace B] [Group G] [TopologicalSpace G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [DistribMulAction G F] [ContinuousSMul G F]
  [NormedAddCommGroup W] [NormedSpace 𝕜 W]
  {β : F →L[𝕜] F →L[𝕜] W}

variable (G P) in
/-- The bilinear map induced on the fibre over {lean}`b` of the associated bundle $`P \times_G F` by
a bilinear map {lean}`β` on {lean}`F`: {lean}`β` read in the preferred chart at {lean}`b`. When
{lean}`β` is invariant under {lean}`G` it reads {lean}`β` in every principal frame,
$`\beta_b ([p, u], [p, v]) = \beta (u, v)` ({forward}`TauCeti.AssociatedBundle.bilinMap_mk`), and so
does not depend on the chart. -/
def bilinMap (β : F →L[𝕜] F →L[𝕜] W) (b : B) :
    AssociatedBundle G P F b →L[𝕜] AssociatedBundle G P F b →L[𝕜] W :=
  -- The fibre is a type synonym of `F`, with the topology and linear structure of `F`.
  β

/-- *The induced fibre map in a principal frame.* For a {lean}`G`-invariant bilinear map {lean}`β`,
the fibre map takes the classes $`[p, u]` and $`[p, v]` to {lean}`β u v`, for every principal frame
{lean}`p`. -/
theorem bilinMap_mk (hβ : ∀ (g : G) (u v : F), β (g • u) (g • v) = β u v) {b : B} (p : P b)
    (u v : F) : bilinMap G P β b (mk G p u) (mk G p v) = β u v := by
  rw [mk_def, mk_def]
  -- In the preferred chart at `b`, the classes have coordinates `g • u` and `g • v`.
  exact hβ _ u v

/-- *The induced fibre map in associated charts.* On the base set of the associated chart at
{lean}`i`, the fibre map is {lean}`β` applied to the chart coordinates. -/
theorem bilinMap_trivializationAt (hβ : ∀ (g : G) (u v : F), β (g • u) (g • v) = β u v)
    {i b : B} (hb : b ∈ (trivializationAt G P i).baseSet) (u v : AssociatedBundle G P F b) :
    β (trivializationAt F (AssociatedBundle G P F) i ⟨b, u⟩).2
        (trivializationAt F (AssociatedBundle G P F) i ⟨b, v⟩).2 =
      bilinMap G P β b u v := by
  let p := (FiberBundle.homeomorphAt G P b).symm 1
  obtain ⟨u, rfl⟩ := (mk_bijective (G := G) (F := F) p).2 u
  obtain ⟨v, rfl⟩ := (mk_bijective (G := G) (F := F) p).2 v
  rw [trivializationAt_mk_snd hb, trivializationAt_mk_snd hb, hβ, bilinMap_mk hβ]

/-! ### Nondegeneracy and positivity -/

/-- The fibre map is left-separating exactly when the bilinear map is. -/
theorem separatingLeft_bilinMap_iff (b : B) :
    (bilinMap G P β b).toLinearMap₁₂.SeparatingLeft ↔ β.toLinearMap₁₂.SeparatingLeft :=
  -- The fibre is a type synonym of `F` and the fibre map is `β` itself.
  Iff.rfl

/-- The fibre map is right-separating exactly when the bilinear map is. -/
theorem separatingRight_bilinMap_iff (b : B) :
    (bilinMap G P β b).toLinearMap₁₂.SeparatingRight ↔ β.toLinearMap₁₂.SeparatingRight :=
  Iff.rfl

/-- *The fibre map is nondegenerate exactly when the bilinear map is.* -/
theorem nondegenerate_bilinMap_iff (b : B) :
    (bilinMap G P β b).toLinearMap₁₂.Nondegenerate ↔ β.toLinearMap₁₂.Nondegenerate :=
  Iff.rfl

/-- *Positive definite invariant forms induce positive definite fibre forms.* -/
theorem bilinMap_self_pos [NormedSpace ℝ F] {β : F →L[ℝ] F →L[ℝ] ℝ}
    (hβ : ∀ (g : G) (u v : F), β (g • u) (g • v) = β u v) (hpos : ∀ u, u ≠ 0 → 0 < β u u)
    {b : B} {x : AssociatedBundle G P F b} (hx : x ≠ 0) : 0 < bilinMap G P β b x x := by
  obtain ⟨p, u, rfl⟩ := exists_mk x
  rw [bilinMap_mk hβ]
  exact hpos u fun hu ↦ hx (by rw [hu, mk_zero])

/-! ### Pullback -/

/-- *The induced fibre map commutes with pullback.* For a continuous map {lean}`f` of the bases, the
comparison between the bundle associated with the pullback principal bundle and the pullback of the
associated bundle carries the fibre map of the former to that of the latter. -/
theorem bilinMap_pullbackEquiv [∀ b, Nonempty (P b)] {B' : Type*} [TopologicalSpace B']
    {K : Type*} [FunLike K B' B] [ContinuousMapClass K B' B] (f : K)
    (hβ : ∀ (g : G) (u v : F), β (g • u) (g • v) = β u v) (x : B')
    (u v : AssociatedBundle G ((f : B' → B) *ᵖ P) F x) :
    bilinMap G P β (f x) (pullbackEquiv f x u) (pullbackEquiv f x v) =
      bilinMap G ((f : B' → B) *ᵖ P) β x u v := by
  let p : ((f : B' → B) *ᵖ P) x := (FiberBundle.homeomorphAt G P (f x)).symm 1
  obtain ⟨u, rfl⟩ := (mk_bijective (G := G) (P := (f : B' → B) *ᵖ P) (F := F) p).2 u
  obtain ⟨v, rfl⟩ := (mk_bijective (G := G) (P := (f : B' → B) *ᵖ P) (F := F) p).2 v
  rw [pullbackEquiv_mk, pullbackEquiv_mk, bilinMap_mk hβ, bilinMap_mk hβ]

end TauCeti.AssociatedBundle
