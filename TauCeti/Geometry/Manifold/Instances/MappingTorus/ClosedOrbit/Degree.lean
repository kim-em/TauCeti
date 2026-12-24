/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Degree.Homological
public import TauCeti.Geometry.Manifold.Instances.MappingTorus.ClosedOrbit.Homology
public import TauCeti.Geometry.Manifold.Orientation.AddCircle
import TauCeti.AlgebraicTopology.Singular.LocalHomology.AddCircle
import scripts.DocRoles

set_option doc.verso true

/-!
# The class of a closed surface covering an orbit torus

Let $`x` be a periodic point of period $`d > 0` of a diffeomorphism $`\varphi`, and let
$`\tau : (\mathbb{R} / \mathbb{Z}) \times (\mathbb{R} / d\mathbb{Z}) \to (\mathbb{R} / \mathbb{Z}) \times Y_\varphi`
be its orbit torus $`(s, \theta) \mapsto (s, [\theta, x])`
({name}`TauCeti.SmoothMappingTorus.orbitTorus`), whose integral class $`\tau_*[T]` is the cross
product $`[\mathbb{R} / \mathbb{Z}] \times [\gamma]` of the unit circle with the closed orbit
$`\gamma` through $`x` ({name}`TauCeti.SmoothMappingTorus.orbitTorusHomologyClass`). A map from a
closed surface that factors through $`\tau` has as its integral class a multiple of that class, and
the multiple is the mapping degree of the factor: if
$`v : C \to (\mathbb{R} / \mathbb{Z}) \times (\mathbb{R} / d\mathbb{Z})` is a $`C^1` map from a
compact connected boundaryless oriented surface with an integral fundamental class $`\mu`, then

$`(\tau \circ v)_* \mu = \pm \deg(v) \cdot [\mathbb{R} / \mathbb{Z}] \times [\gamma]`,

with a sign comparing $`\mu` with the orientation of $`C`
({forward}`TauCeti.SmoothMappingTorus.exists_singularHomologyMap_orbitTorus_comp_eq_smul`). So the
covering multiplicity of a map onto an orbit torus is its integral multiplicity over the orbit-torus
class, the class whose multiples by the number of traversals of a primitive orbit are the classes of
the orbit tori of its iterates
({name}`TauCeti.SmoothMappingTorus.orbitTorusHomologyClass_const_mul`).

The proof applies the degree formula for fundamental classes
({name}`TauCeti.Manifold.Orientation.exists_singularHomologyMap_int_eq_degree_smul`) to $`v` and the
fundamental class $`[\mathbb{R} / \mathbb{Z}] \times [\mathbb{R} / d\mathbb{Z}]` of the parameter
torus ({name}`TauCeti.isFundamentalClass_addCircleProdFundamentalClass`), which $`\tau` carries to
the orbit-torus class
({name}`TauCeti.SmoothMappingTorus.singularHomologyMap_orbitTorus_addCircleProdFundamentalClass`).

## Main results

* {forward}`TauCeti.SmoothMappingTorus.exists_singularHomologyMap_orbitTorus_comp_eq_smul`: a closed
  surface covering an orbit torus by a map of degree $`m` has class $`\pm m` times the orbit-torus
  class.

## References

* J. W. Milnor, _Topology from the Differentiable Viewpoint_, University Press of Virginia, 1965,
  §5 (the degree as a signed count of preimages).
* E.-N. Ionel and T. H. Parker, _Gromov invariants and symplectic maps_, Mathematische Annalen
  314 (1999), 127–158 (multiply covered tori over periodic orbits in $`S^1 \times Y_{\varphi}`).
-/

public noncomputable section

open Module
open scoped Manifold ContDiff

namespace TauCeti.SmoothMappingTorus

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}
  {φ : M ≃ₘ^n⟮I, I⟯ M} {d : ℕ} {x : M}
  {E' H' C : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] [TopologicalSpace C]
  [ChartedSpace H' C] [IsManifold I' 1 C] [T2Space C] [CompactSpace C] [ConnectedSpace C]

/-- *A closed surface covering an orbit torus has a multiple of its class.* Let {lean}`x` be a
periodic point of period $`d > 0`, and let {lean}`v` be a $`C^1` map from a compact connected
boundaryless surface {lean}`C`, with an orientation {lean}`o` and an integral fundamental class
{lean}`μ`, to the parameter torus $`(\mathbb{R} / \mathbb{Z}) \times (\mathbb{R} / d\mathbb{Z})`,
oriented as the product of the positive orientations of its circles. Then the composite of {lean}`v`
with the orbit torus $`\tau` of {lean}`x` sends {lean}`μ` to $`\pm \deg(v)` times the orbit-torus
class $`[\mathbb{R} / \mathbb{Z}] \times [\gamma]`, with a sign $`s = \pm1` comparing {lean}`μ` with
{lean}`o`. -/
theorem exists_singularHomologyMap_orbitTorus_comp_eq_smul (hE' : finrank ℝ E' = 2)
    [Fact (0 < (d : ℝ))] (hx : Function.IsPeriodicPt φ d x)
    (o : Manifold.Orientation I' C (Fin 2))
    {μ : ((singularChains ℤ).obj (TopCat.of C)).homology 2}
    (hμ : IsFundamentalClass (M := C) (N := ModuleCat.of ℤ ℤ) μ)
    {v : C → UnitAddCircle × AddCircle (d : ℝ)} (hv : ContMDiff I' (𝓘(ℝ).prod 𝓘(ℝ)) 1 v) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      ContinuousMap.singularHomologyMap ℤ 2
          ⟨orbitTorus φ hx ∘ v, (continuous_orbitTorus hx).comp hv.continuous⟩ μ =
        (s * degree o ((AddCircle.orientation 1).prod (AddCircle.orientation (d : ℝ))) v) •
          orbitTorusHomologyClass hx := by
  obtain ⟨s, hs, h⟩ := Manifold.Orientation.exists_singularHomologyMap_int_eq_degree_smul
    (k := 1) hE' (by simp) o ((AddCircle.orientation 1).prod (AddCircle.orientation (d : ℝ)))
    (f := ⟨v, hv.continuous⟩) hv hμ (isFundamentalClass_addCircleProdFundamentalClass 1 d)
  -- The degree formula is stated in degree `1 + 1`, which is `2`.
  replace h : ContinuousMap.singularHomologyMap ℤ 2 ⟨v, hv.continuous⟩ μ =
      (s * degree o ((AddCircle.orientation 1).prod (AddCircle.orientation (d : ℝ))) v) •
        addCircleProdFundamentalClass 1 d := h
  refine ⟨s, hs, ?_⟩
  have hcomp : (⟨orbitTorus φ hx ∘ v, (continuous_orbitTorus hx).comp hv.continuous⟩ :
      C(C, UnitAddCircle × SmoothMappingTorus φ)) =
      (⟨orbitTorus φ hx, continuous_orbitTorus hx⟩ :
        C(UnitAddCircle × AddCircle (d : ℝ), UnitAddCircle × SmoothMappingTorus φ)).comp
        ⟨v, hv.continuous⟩ := rfl
  rw [hcomp, ContinuousMap.singularHomologyMap_comp, h, map_zsmul,
    singularHomologyMap_orbitTorus_addCircleProdFundamentalClass]

end TauCeti.SmoothMappingTorus
