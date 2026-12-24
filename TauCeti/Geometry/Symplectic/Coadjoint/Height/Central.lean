/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Bott.Intrinsic
public import TauCeti.Geometry.Manifold.Morse.CriticalPoints
public import TauCeti.Geometry.Manifold.Morse.Index
public import TauCeti.Geometry.Symplectic.Coadjoint.Orbit
import scripts.DocRoles

set_option doc.verso true

/-!
# Heights of central elements and heights on central orbits

Let $`G` be a real Lie group with finite-dimensional boundaryless model and Lie algebra
$`\mathfrak{g}`, fix $`\nu \in \mathfrak{g}^*`, and let $`O = G / G_{\nu}` be its coadjoint orbit
with orbit map $`\mu : O \to \mathfrak{g}^*`, so that the height of $`X \in \mathfrak{g}` is
$`f_X = \langle\mu, X\rangle`. This file treats the two degenerate ends of the Morse theory of
heights: central elements $`X`, and central labels $`\nu`.

*Central elements.* If $`\operatorname{Ad}_g Z = Z` for every $`g \in G`, for instance if $`Z` lies
in the centre of $`\mathfrak{g}` and $`G` is connected, then $`f_Z` is the constant $`\nu(Z)`
({forward}`Module.Dual.orbitMap_coadjointRepresentation_apply_of_mem_invariants`), since
$`(\operatorname{Ad}^*_g \nu)(Z) = \nu(\operatorname{Ad}_{g^{-1}} Z)`. So central components only
add a constant to a height, $`f_{X + Z} = f_X + \nu(Z)`
({forward}`Module.Dual.orbitMap_coadjointRepresentation_add_apply_of_mem_invariants`). The height of
a central element, for instance $`X = 0`, has the whole orbit as critical set, with Morse index $`0`
everywhere; it is always Morse–Bott, and it is Morse exactly when the orbit is zero-dimensional,
that is when $`\mathfrak{g}_{\nu} = \mathfrak{g}`
({forward}`Module.Dual.isMorse_orbitMap_coadjointRepresentation_apply_iff_lieAnnihilator_eq_top`).

*Central labels.* The orbit is zero-dimensional exactly when the infinitesimal stabilizer
$`\mathfrak{g}_{\nu} = \{\xi \mid [\xi, \nu] = 0\}` is all of $`\mathfrak{g}`
({name}`Module.Dual.subsingleton_quotientModelSpace_iff_lieAnnihilator_eq_top`). This holds when
$`\nu` is fixed by the coadjoint action, for instance $`\nu = 0`
({name}`Module.Dual.lieAnnihilator_eq_top_of_mem_invariants`), and then the orbit is a single point.
On a zero-dimensional orbit every height is a Morse function, with Morse index $`0` at each point. A
commutative Lie group, such as a torus, has trivial coadjoint action, so all its coadjoint orbits
are points
({name}`Module.Dual.subsingleton_quotient_stabilizer_coadjointRepresentation_of_isMulCommutative`)
and all its heights are Morse functions of index $`0`. These facts about orbits and stabilizers,
which do not involve heights, are in
{module}`TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Orbit` and
{module}`TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Stabilizer`; this file proves the
Morse statements.

## References

* R. Bott, _An application of the Morse theory to the topology of Lie groups_, Bull. Soc. Math.
  France 84 (1956), 251–281.
* A. A. Kirillov, _Lectures on the Orbit Method_, Graduate Studies in Mathematics 64, AMS, 2004,
  Section 1.2.
-/

public section

noncomputable section

open Function Module Manifold TauCeti TauCeti.Lie
open scoped Manifold ContDiff

namespace Module.Dual

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  (ν : Module.Dual ℝ (GroupLieAlgebra I G))

/-! ### Heights of central elements -/

section Central

variable {X Z : GroupLieAlgebra I G}

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- *The height of a central element is constant.* If $`Z \in \mathfrak{g}` is fixed by the adjoint
action of {lean}`G`, its height takes the value $`\nu(Z)` at every point of the coadjoint orbit of
{lean}`ν`. -/
theorem orbitMap_coadjointRepresentation_apply_of_mem_invariants
    (hZ : Z ∈ (adjointRepresentation ℝ I G).invariants)
    (x : G ⧸ (coadjointRepresentation ℝ I G).stabilizer ν) :
    (coadjointRepresentation ℝ I G).orbitMap ν x Z = ν Z := by
  induction x using QuotientGroup.induction_on with
  | H g =>
    rw [Representation.orbitMap_mk, coadjointRepresentation_apply,
      ← adjointRepresentation_apply (𝕜 := ℝ), (Representation.mem_invariants _ Z).1 hZ]

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- *Central components add a constant to a height.* If $`Z \in \mathfrak{g}` is fixed by the
adjoint action of {lean}`G`, then $`f_{X + Z} = f_X + \nu(Z)` on the coadjoint orbit of {lean}`ν`.
-/
theorem orbitMap_coadjointRepresentation_add_apply_of_mem_invariants
    (hZ : Z ∈ (adjointRepresentation ℝ I G).invariants)
    (x : G ⧸ (coadjointRepresentation ℝ I G).stabilizer ν) :
    (coadjointRepresentation ℝ I G).orbitMap ν x (X + Z) =
      (coadjointRepresentation ℝ I G).orbitMap ν x X + ν Z := by
  rw [map_add, ν.orbitMap_coadjointRepresentation_apply_of_mem_invariants hZ]

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- The height of an element fixed by the adjoint action is the constant function $`\nu(Z)`. -/
private theorem orbitMap_coadjointRepresentation_apply_eq_const
    (hZ : Z ∈ (adjointRepresentation ℝ I G).invariants) :
    (fun x ↦ (coadjointRepresentation ℝ I G).orbitMap ν x Z) = fun _ ↦ ν Z :=
  funext (ν.orbitMap_coadjointRepresentation_apply_of_mem_invariants hZ)

/-- *The critical set of the height of a central element* is the whole coadjoint orbit. -/
theorem criticalPoints_orbitMap_coadjointRepresentation_apply_of_mem_invariants
    (hZ : Z ∈ (adjointRepresentation ℝ I G).invariants) :
    criticalPoints
        𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν))
        (fun x ↦ (coadjointRepresentation ℝ I G).orbitMap ν x Z) = Set.univ := by
  rw [ν.orbitMap_coadjointRepresentation_apply_eq_const hZ, criticalPoints_const]

/-- *The Morse index of the height of a central element* is $`0` at every point of the coadjoint
orbit. -/
theorem manifoldMorseIndex_orbitMap_coadjointRepresentation_apply_of_mem_invariants
    (hZ : Z ∈ (adjointRepresentation ℝ I G).invariants)
    (x : G ⧸ (coadjointRepresentation ℝ I G).stabilizer ν) :
    manifoldMorseIndex
        𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν))
        (fun x ↦ (coadjointRepresentation ℝ I G).orbitMap ν x Z) x = 0 := by
  rw [ν.orbitMap_coadjointRepresentation_apply_eq_const hZ, manifoldMorseIndex_const]

/-- *The height of a central element is Morse–Bott*, with the whole coadjoint orbit as its
critical manifold. -/
theorem isMorseBott_orbitMap_coadjointRepresentation_apply_of_mem_invariants
    (hZ : Z ∈ (adjointRepresentation ℝ I G).invariants) :
    IsMorseBott 𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν))
      (fun x ↦ (coadjointRepresentation ℝ I G).orbitMap ν x Z) := by
  rw [ν.orbitMap_coadjointRepresentation_apply_eq_const hZ]
  exact isMorseBott_const _

end Central

/-! ### Zero-dimensional orbits -/

/-- *The height of a central element is Morse exactly on zero-dimensional orbits.* If
$`Z \in \mathfrak{g}` is fixed by the adjoint action of {lean}`G`, its height is a Morse function on
the coadjoint orbit of {lean}`ν` exactly when the infinitesimal stabilizer $`\mathfrak{g}_{\nu}` is
all of $`\mathfrak{g}`. -/
theorem isMorse_orbitMap_coadjointRepresentation_apply_iff_lieAnnihilator_eq_top
    {Z : GroupLieAlgebra I G} (hZ : Z ∈ (adjointRepresentation ℝ I G).invariants) :
    IsMorse 𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν))
        (fun x ↦ (coadjointRepresentation ℝ I G).orbitMap ν x Z) ↔
      lieAnnihilator ℝ (GroupLieAlgebra I G) ν = ⊤ := by
  rw [ν.orbitMap_coadjointRepresentation_apply_eq_const hZ, isMorse_const_iff,
    subsingleton_quotientModelSpace_iff_lieAnnihilator_eq_top]

variable {ν}

/-- *Heights on a zero-dimensional orbit are Morse.* If the infinitesimal stabilizer
$`\mathfrak{g}_{\nu}` is all of $`\mathfrak{g}`, every height is a Morse function on the coadjoint
orbit of {lean}`ν`. -/
theorem isMorse_orbitMap_coadjointRepresentation_apply_of_lieAnnihilator_eq_top
    (hν : lieAnnihilator ℝ (GroupLieAlgebra I G) ν = ⊤) (X : GroupLieAlgebra I G) :
    IsMorse 𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν))
      (fun x ↦ (coadjointRepresentation ℝ I G).orbitMap ν x X) :=
  have := (subsingleton_quotientModelSpace_iff_lieAnnihilator_eq_top ν).2 hν
  isMorse_of_subsingleton

/-- *Heights on a zero-dimensional orbit have Morse index $`0`.* If the infinitesimal stabilizer
$`\mathfrak{g}_{\nu}` is all of $`\mathfrak{g}`, every height has Morse index $`0` at every point of
the coadjoint orbit of {lean}`ν`. -/
theorem manifoldMorseIndex_orbitMap_coadjointRepresentation_apply_of_lieAnnihilator_eq_top
    (hν : lieAnnihilator ℝ (GroupLieAlgebra I G) ν = ⊤) (X : GroupLieAlgebra I G)
    (x : G ⧸ (coadjointRepresentation ℝ I G).stabilizer ν) :
    manifoldMorseIndex
        𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν))
        (fun x ↦ (coadjointRepresentation ℝ I G).orbitMap ν x X) x = 0 :=
  have := (subsingleton_quotientModelSpace_iff_lieAnnihilator_eq_top ν).2 hν
  manifoldMorseIndex_eq_zero_of_subsingleton

end Module.Dual
