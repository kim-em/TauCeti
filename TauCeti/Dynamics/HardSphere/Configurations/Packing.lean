/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.Configurations
public import TauCeti.Dynamics.HardSphere.PositionSpace.Packing
public import TauCeti.Dynamics.HardSphere.PositionSpace.Torus
import scripts.DocRoles

set_option doc.verso true

/-!
# Packing bounds for hard-core sets

In a flat position space $`X` of dimension $`d` with injectivity radius $`\rho`, the open balls of
radius $`\varepsilon/2` around the positions of a configuration in the closed hard-core set
$`\operatorname{hardCoreSet}(\varepsilon, N)` are disjoint, and for $`0 < \varepsilon \le 2\rho`
each has volume $`\omega_d (\varepsilon/2)^d`. So $`\operatorname{hardCoreSet}(\varepsilon, N)` is
empty as soon as $`N > \operatorname{vol}(X) / (\omega_d (\varepsilon/2)^d)`
({forward}`HardSphere.hardCoreSet_eq_empty_of_volume_div_lt`). On a lattice torus
$`\mathbb{R}^d / L` the total volume is the covolume of $`L`
({forward}`HardSphere.hardCoreSet_latticeTorus_eq_empty_of_covolume_div_lt`).

The condition $`\varepsilon \le 2\rho` is needed: above twice the injectivity radius the balls wrap
around the torus, and on the unit circle $`\operatorname{hardCoreSet}(3/2, 1)` is everything
although $`1 > 1/(2 \cdot 3/4)`.

## References

* T. Bodineau, I. Gallagher, L. Saint-Raymond and S. Simonella, *Statistical dynamics of a hard
  sphere gas: fluctuating Boltzmann equation and large deviations*, Ann. of Math. *198* (2023);
  arXiv:2008.10403v2, §1.1, p. 2 (the bound on the number of particles in a torus).
-/

public section

open Function Set MeasureTheory TauCeti TauCeti.HardSphere TauCeti.HardSphere.FlatPositionSpace
open scoped ENNReal

namespace HardSphere

variable {d : ℕ} {X V : Type*} [NormedAddCommGroup X] [ProperSpace X] [MeasureSpace X]
  [BorelSpace X] [FlatPositionSpace d X]

/-- *Packing.* For $`0 < \varepsilon \le 2\rho`, with $`\rho` the injectivity radius, the closed
hard-core set $`\operatorname{hardCoreSet}(\varepsilon, N)` is empty when {lean}`N` exceeds the
total volume divided by the volume $`\omega_d (\varepsilon/2)^d` of a ball of radius
$`\varepsilon/2`. -/
theorem hardCoreSet_eq_empty_of_volume_div_lt {ε : ℝ} (hε : 0 < ε)
    (hρ : ENNReal.ofReal ε ≤ 2 * radius d X) {N : ℕ}
    (hN : volume (univ : Set X) / (unitBallVolume d * ENNReal.ofReal (ε / 2) ^ d) < N) :
    hardCoreSet (X := X) (V := V) ε N = ∅ := by
  refine eq_empty_of_forall_notMem fun Z hZ ↦ ?_
  refine not_pairwise_of_volume_div_lt_card (fun i ↦ (Z i).1) hε hρ (by simpa using hN) ?_
  exact mem_hardCoreSet_iff_norm.1 hZ

/-- *Packing on a lattice torus.* For $`0 < \varepsilon \le 2\rho`, with $`\rho` the injectivity
radius of the lattice {lean}`L`, the closed hard-core set
$`\operatorname{hardCoreSet}(\varepsilon, N)` of $`\mathbb{R}^d / L` is empty when
$`N > \operatorname{covolume}(L) / (\omega_d (\varepsilon/2)^d)`. -/
theorem hardCoreSet_latticeTorus_eq_empty_of_covolume_div_lt (L : Submodule ℤ
    (EuclideanSpace ℝ (Fin d))) [DiscreteTopology L] [IsZLattice ℝ L] {ε : ℝ} (hε : 0 < ε)
    (hρ : ENNReal.ofReal ε ≤ 2 * LatticeTorus.injectivityRadius L) {N : ℕ}
    (hN : ENNReal.ofReal (ZLattice.covolume L (volume : Measure (EuclideanSpace ℝ (Fin d)))) /
      (unitBallVolume d * ENNReal.ofReal (ε / 2) ^ d) < N) :
    hardCoreSet (X := LatticeTorus L) (V := V) ε N = ∅ :=
  hardCoreSet_eq_empty_of_volume_div_lt hε (by rwa [LatticeTorus.radius_eq])
    (by rwa [LatticeTorus.volume_univ])

end HardSphere
