/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Reparametrizing the time of a homotopy

For a homotopy $`F` from $`f_0` to $`f_1` and a continuous self-map $`r` of the unit interval fixing
$`0` and $`1`, the map $`(s, x) \mapsto F(r(s), x)` is again a homotopy from $`f_0` to $`f_1`: it
passes through the same maps as $`F`, at the times prescribed by $`r`. It keeps every property that
the maps of $`F` have, so it is also a homotopy with that property. Comparing two homotopies with
the same ends, as for a reparametrization, only needs their maps at the times strictly between $`0`
and $`1` ({forward}`ContinuousMap.HomotopyWith.ext_of_mem_Ioo`).

## Main definitions

* {forward}`ContinuousMap.Homotopy.reparamTime`: the homotopy $`F` with its time reparametrized by
  $`r`.
* {forward}`ContinuousMap.HomotopyWith.reparamTime`: the same for homotopies through maps with a
  property.

## Main results

* {forward}`ContinuousMap.HomotopyWith.ext_of_mem_Ioo`: a homotopy is determined by its maps at the
  times in $`(0, 1)`.
-/

public section

open unitInterval

namespace ContinuousMap

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f₀ f₁ : C(X, Y)}

namespace Homotopy

/-- The homotopy {lean}`F` with its time reparametrized by a continuous self-map {lean}`r` of the
unit interval fixing $`0` and $`1`: at time $`s` it is the map of {lean}`F` at time $`r(s)`. -/
def reparamTime (F : Homotopy f₀ f₁) (r : I → I) (hr : Continuous r) (hr₀ : r 0 = 0)
    (hr₁ : r 1 = 1) : Homotopy f₀ f₁ where
  toFun q := F (r q.1, q.2)
  continuous_toFun := F.continuous.comp ((hr.comp continuous_fst).prodMk continuous_snd)
  map_zero_left x := by simp [hr₀]
  map_one_left x := by simp [hr₁]

/-- At time $`s`, the reparametrized homotopy is {lean}`F` at time $`r(s)`. -/
@[simp]
theorem reparamTime_apply (F : Homotopy f₀ f₁) {r : I → I} (hr : Continuous r) (hr₀ : r 0 = 0)
    (hr₁ : r 1 = 1) (q : I × X) : F.reparamTime r hr hr₀ hr₁ q = F (r q.1, q.2) :=
  (rfl)

/-- Reparametrizing time by the identity does not change a homotopy. -/
@[simp]
theorem reparamTime_id (F : Homotopy f₀ f₁) : F.reparamTime id continuous_id rfl rfl = F := by
  ext
  simp

end Homotopy

namespace HomotopyWith

variable {P : C(X, Y) → Prop}

/-- The homotopy {lean}`F` through maps with the property {lean}`P`, with its time reparametrized by
a continuous self-map {lean}`r` of the unit interval fixing $`0` and $`1`: at time $`s` it is the
map of {lean}`F` at time $`r(s)`, which still has the property {lean}`P`. -/
def reparamTime (F : HomotopyWith f₀ f₁ P) (r : I → I) (hr : Continuous r) (hr₀ : r 0 = 0)
    (hr₁ : r 1 = 1) : HomotopyWith f₀ f₁ P where
  toHomotopy := F.toHomotopy.reparamTime r hr hr₀ hr₁
  prop' s := F.prop (r s)

/-- At time $`s`, the reparametrized homotopy is {lean}`F` at time $`r(s)`. -/
@[simp]
theorem reparamTime_apply (F : HomotopyWith f₀ f₁ P) {r : I → I} (hr : Continuous r)
    (hr₀ : r 0 = 0) (hr₁ : r 1 = 1) (q : I × X) : F.reparamTime r hr hr₀ hr₁ q = F (r q.1, q.2) :=
  (rfl)

/-- Reparametrizing time by the identity does not change a homotopy. -/
@[simp]
theorem reparamTime_id (F : HomotopyWith f₀ f₁ P) :
    F.reparamTime id continuous_id rfl rfl = F := by
  ext
  simp

/-- *A homotopy is determined by its maps at the times $`r \in (0, 1)`*, since its maps at the
times $`0` and $`1` are its ends. -/
theorem ext_of_mem_Ioo {F G : HomotopyWith f₀ f₁ P}
    (h : ∀ (r : I) (x : X), (r : ℝ) ∈ Set.Ioo 0 1 → F (r, x) = G (r, x)) : F = G := by
  ext ⟨r, x⟩
  rcases eq_or_ne r 0 with rfl | hr₀
  · simp
  rcases eq_or_ne r 1 with rfl | hr₁
  · simp
  exact h r x ⟨unitInterval.pos_iff_ne_zero.2 hr₀, unitInterval.lt_one_iff_ne_one.2 hr₁⟩

end HomotopyWith

end ContinuousMap
