/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.SphereMappingCone.Comp
public import TauCeti.AlgebraicTopology.HopfInvariant.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Precomposition and the Hopf invariant

For $`f : S^{2n+3} \to S^{n+2}` and a self-map $`g` of $`S^{2n+3}` of degree $`a`, the map
{name}`TauCeti.sphereMappingConeCompMap` applied to $`f` and $`g` from the two-cell complex of
$`f \circ g` to that of $`f` pulls the generator $`u` of $`H^{n+2}` back to the generator $`u'`, and
the generator $`v` of $`H^{2n+4}` back to $`a \cdot v'`. Naturality of the cup product then gives
$`u' \smile u' = H(f) \cdot a \cdot v'`, that is, *$`H(f \circ g) = \deg g \cdot H(f)`*
({forward}`TauCeti.hopfInvariant_comp`). Precomposing with a map of degree $`-1`, such as a
reflection, therefore changes the sign of the Hopf invariant: this corrects the orientation of the
source sphere.

## Main declarations

* {forward}`TauCeti.hopfInvariant_comp`: $`H(f \circ g) = \deg g \cdot H(f)`.

## References

* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 4.B (properties of the Hopf invariant).
-/

public section

noncomputable section

open CategoryTheory Metric

namespace TauCeti

section Hopf

variable {ι : Type} [Fintype ι] {n : ℕ} (h : Fintype.card ι = n + 1 + 1 + 1)
  (f : C(sphere (0 : EuclideanSpace ℝ (Fin (2 * n + 3 + 1))) 1, sphere (0 : EuclideanSpace ℝ ι) 1))
  (g : C(sphere (0 : EuclideanSpace ℝ (Fin (2 * n + 3 + 1))) 1,
    sphere (0 : EuclideanSpace ℝ (Fin (2 * n + 3 + 1))) 1))

attribute [local instance 1100] ModuleCat.instLinear

/-- *Precomposition multiplies the Hopf invariant by the degree.* If $`g : S^{2n+3} \to S^{2n+3}`
has degree {lean}`a`, that is, acts on $`H_{2n+3}(S^{2n+3}; \mathbb{Z})` as multiplication by
{lean}`a`, then $`H(f \circ g) = a \cdot H(f)` for every $`f : S^{2n+3} \to S^{n+2}`. -/
theorem hopfInvariant_comp {a : ℤ}
    (hg : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * n + 3)).obj
      (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom g) = a • 𝟙 _) :
    hopfInvariant h (f.comp g) = a * hopfInvariant h f := by
  have hk : n + 1 + 1 < 2 * n + 3 := by omega
  rw [hopfInvariant_eq_iff,
    ← singularCohomologyMap_sphereMappingConeCompMap_sphereMappingConeSphereClass h hk f g,
    TopCat.singularCup_naturality, singularCup_sphereMappingConeSphereClass_self, map_zsmul,
    singularCohomologyMap_sphereMappingConeCompMap_sphereMappingConeTopCellClass h hk f g ℤ hg,
    smul_smul, mul_comm (hopfInvariant h f) a]

end Hopf

end TauCeti
