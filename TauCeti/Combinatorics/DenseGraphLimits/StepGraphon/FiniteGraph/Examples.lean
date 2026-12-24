/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import TauCeti.Combinatorics.DenseGraphLimits.StepGraphon.FiniteGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import scripts.DocRoles

set_option doc.verso true

/-!
# Computed examples of finite graph graphons

This file verifies two computed values for finite graph graphons: $`t(K_2, W_{K_4}) = 3/4` and
$`t(K_3, W_{C_5}) = 0`.

## Main results

* {forward}`TauCeti.DenseGraphLimits.homDensity_top_two_finiteGraphGraphon_top_four` — the edge
  density of $`K_4`;
* {forward}`TauCeti.DenseGraphLimits.homDensity_top_three_finiteGraphGraphon_cycleGraph_five` —
  $`C_5` is triangle-free.
-/

public section

noncomputable section

open MeasureTheory

open scoped unitInterval

namespace TauCeti

namespace DenseGraphLimits

/-- *The edge density of $`K_4`.* $`t(K_2, W_{K_4}) = 3/4`: of the $`16` ordered pairs of vertices
of the complete graph on four vertices, the $`12` with distinct entries are adjacent.

This value checks the end of the pipeline: it pins the homomorphism count $`12`, the
{name}`homDensityFin` denominator $`4^2`, and the applicability of the compatibility theorem. The
graphon-side integral and the cell volumes are inherited from that theorem. -/
theorem homDensity_top_two_finiteGraphGraphon_top_four :
    homDensity (⊤ : SimpleGraph (Fin 2)) (finiteGraphGraphon (⊤ : SimpleGraph (Fin 4)))
      = 3 / 4 := by
  have hcount : Nat.card ((⊤ : SimpleGraph (Fin 2)) →g (⊤ : SimpleGraph (Fin 4))) = 12 := by
    rw [SimpleGraph.card_hom_eq_card_adjPreservingMaps, Nat.card_eq_fintype_card]
    decide
  rw [homDensity_finiteGraphGraphon _ (by norm_num), homDensityFin_def, hcount]
  norm_num

/-- *$`C_5` is triangle-free.* $`t(K_3, W_{C_5}) = 0`: no map {lean}`Fin 3 → Fin 5` sends all three
edges of a triangle to edges of the five-cycle, so the density vanishes exactly rather than
approximately. -/
theorem homDensity_top_three_finiteGraphGraphon_cycleGraph_five :
    homDensity (⊤ : SimpleGraph (Fin 3)) (finiteGraphGraphon (SimpleGraph.cycleGraph 5)) = 0 := by
  have hcount : Nat.card ((⊤ : SimpleGraph (Fin 3)) →g SimpleGraph.cycleGraph 5) = 0 := by
    rw [SimpleGraph.card_hom_eq_card_adjPreservingMaps, Nat.card_eq_fintype_card]
    decide
  rw [homDensity_finiteGraphGraphon _ (by norm_num), homDensityFin_def, hcount]
  norm_num

end DenseGraphLimits

end TauCeti
