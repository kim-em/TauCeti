/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.ForwardSemiflow.Basic
public import TauCeti.Analysis.Convex.Cone.StrictInward
import scripts.DocRoles

set_option doc.verso true

/-!
# Interior entry and persistence of inward forward semiflows

Proves that the maximal forward semiflow {name}`TauCeti.forwardSemiflow` of a strictly inward vector
field in a convex set $`C` immediately enters and remains in $`\operatorname{interior}(C)`
({forward}`Convex.forwardSemiflow_mem_interior`,
{forward}`Convex.forwardSemiflow_mem_interior_of_mem_interior`, and the
{name (full := Set.MapsTo)}`MapsTo` lemmas on $`U \cap C` and $`U \cap \operatorname{interior}(C)`
for time-$`T` maps). Local existence/continuity and $`C^m` regularity appear in
{module -checked}`TauCeti.Analysis.ODE.InwardSemiflow.Existence` and
{module -checked}`TauCeti.Analysis.ODE.InwardSemiflow.Smooth`, and quadratic deformations appear in
{module -checked}`TauCeti.Analysis.ODE.InwardSemiflow.Deformation.Basic`.

## References

* J. M. Lee, _Introduction to Smooth Manifolds_, 2nd ed., Springer, 2012, Chapter 9,
  Theorems 9.12 and 9.24–9.26.
* H. Brezis, _On a characterization of flow-invariant sets_, Comm. Pure Appl. Math. 23 (1970),
  261–263.
-/

public section

open Set

section ForwardSemiflowGeometry

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C S : Set E} {X : E → E} {x : E}

/-- *Interior entry and persistence of {name}`forwardSemiflow`.* When $`S \subseteq C` for a convex
set {lean}`C` and {lean}`X` is strictly inward to {lean}`C` on {lean}`S`,
{lean}`forwardSemiflow X S` lies in {lean}`interior C` at every strictly positive time in its
forward interval. -/
theorem Convex.forwardSemiflow_mem_interior (hC : Convex ℝ C) (hSC : S ⊆ C)
    (hX_in : ∀ y ∈ S, X y ∈ strictInwardCone C y)
    {t : ℝ} (ht : t ∈ forwardSemiflowInterval X S x) (ht_pos : 0 < t) :
    forwardSemiflow X S t x ∈ interior C := by
  obtain ⟨_, _, _, htI, hγt, _, hS, hγ'⟩ := exists_integralCurve_apply_eq_forwardSemiflow ht
  rw [← hγt]
  exact hC.mapsTo_Ioo_interior_of_hasDerivWithinAt_Ico_of_mem_strictInwardCone (hS.mono_right hSC)
    (fun _ hs ↦ hγ' _ (Ioo_subset_Ico_self hs))
    (fun _ hs ↦ hX_in _ (hS (Ioo_subset_Ico_self hs))) ⟨ht_pos, htI.2⟩

/-- If {lean}`x ∈ interior C`, then {lean}`forwardSemiflow X S t x ∈ interior C` for all times
{lean}`t` in its forward interval (including $`t = 0`). -/
theorem Convex.forwardSemiflow_mem_interior_of_mem_interior (hC : Convex ℝ C) (hSC : S ⊆ C)
    (hX_in : ∀ y ∈ S, X y ∈ strictInwardCone C y)
    (hx : x ∈ interior C) {t : ℝ} (ht : t ∈ forwardSemiflowInterval X S x) :
    forwardSemiflow X S t x ∈ interior C := by
  rcases (nonneg_of_mem_forwardSemiflowInterval ht).eq_or_lt with rfl | ht_pos
  exacts [by simpa using hx, hC.forwardSemiflow_mem_interior hSC hX_in ht ht_pos]

/-- *Interior entry of the time-{lean}`T` inward semiflow map.* When {lean}`X` is strictly inward to
the convex set {lean}`C` on $`U \cap C`, $`0 < T`, and {lean}`T` lies in
{lean}`forwardSemiflowInterval X (U ∩ C) x` for every $`x \in U \cap C`, the time-{lean}`T` map
{lean}`forwardSemiflow X (U ∩ C) T` sends $`U \cap C` into {lean}`U ∩ interior C`. -/
theorem Convex.mapsTo_forwardSemiflow_inter_interior {C U : Set E} (hC : Convex ℝ C)
    {X : E → E} (hX_in : ∀ x ∈ U ∩ C, X x ∈ strictInwardCone C x) {T : ℝ}
    (hT_pos : 0 < T) (hT : ∀ x ∈ U ∩ C, T ∈ forwardSemiflowInterval X (U ∩ C) x) :
    MapsTo (forwardSemiflow X (U ∩ C) T) (U ∩ C) (U ∩ interior C) :=
  fun x hx ↦ ⟨(forwardSemiflow_mem (hT x hx)).1,
    hC.forwardSemiflow_mem_interior inter_subset_right hX_in (hT x hx) hT_pos⟩

/-- *Interior preservation of the time-{lean}`T` inward semiflow map.* When {lean}`X` is strictly
inward to the convex set {lean}`C` on $`U \cap C` and {lean}`T` lies in
{lean}`forwardSemiflowInterval X (U ∩ C) x` for every {lean}`x ∈ U ∩ interior C`,
{lean}`forwardSemiflow X (U ∩ C) T` maps {lean}`U ∩ interior C` into itself. -/
theorem Convex.mapsTo_forwardSemiflow_inter_interior_of_mem_interior {C U : Set E}
    (hC : Convex ℝ C) {X : E → E}
    (hX_in : ∀ x ∈ U ∩ C, X x ∈ strictInwardCone C x) {T : ℝ}
    (hT : ∀ x ∈ U ∩ interior C, T ∈ forwardSemiflowInterval X (U ∩ C) x) :
    MapsTo (forwardSemiflow X (U ∩ C) T) (U ∩ interior C) (U ∩ interior C) :=
  fun x hx ↦ ⟨(forwardSemiflow_mem (hT x hx)).1,
    hC.forwardSemiflow_mem_interior_of_mem_interior inter_subset_right hX_in hx.2 (hT x hx)⟩

end ForwardSemiflowGeometry
