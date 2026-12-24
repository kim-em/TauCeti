/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.AddCircle.IntersectionForm
public import TauCeti.Geometry.Symplectic.Manifold.Suspension.Cross.Period
public import TauCeti.Geometry.Symplectic.Manifold.Suspension.EmbeddedTorus
import scripts.DocRoles

set_option doc.verso true

/-!
# Poincaré duals of pulled-back classes in a symplectic suspension

Let $`\varphi` be a diffeomorphism of a compact smooth manifold $`M` whose smooth mapping torus
$`Y_{\varphi}` is a closed three-manifold with a homological orientation $`o_Y`, for instance the
one of the smooth orientation of $`Y_{\varphi}` descended from an orientation of a surface $`M`
preserved by $`\varphi`
({name (scope := "TauCeti.Geometry.Manifold.Instances.MappingTorus.Orientation")}`TauCeti.SmoothMappingTorus.orientation`,
{name (full := TauCeti.Manifold.Orientation.toHomologicalOrientation)}`Manifold.Orientation.toHomologicalOrientation`).
Give $`X_{\varphi} = (\mathbb{R} / \mathbb{Z}) \times Y_{\varphi}` the product of the orientation of
the circle whose fundamental class is the circuit class $`[\mathbb{R} / \mathbb{Z}]` with $`o_Y`.
For this orientation the Poincaré dual in $`X_{\varphi}` of a class $`\operatorname{pr}_2^* \psi`
pulled back from $`Y_{\varphi}` is, read with chain coefficients $`\mathbb{Z}`, the cross product
$`[\mathbb{R} / \mathbb{Z}] \times \operatorname{PD}_Y(\psi)`
({name}`TauCeti.HomologicalOrientation`
{name (full := TauCeti.HomologicalOrientation.uliftIntHomologyIso_hom_secondPoincareDualEquiv_singularCohomologyMap_snd_addCircle_prod)}`uliftIntHomologyIso_hom_secondPoincareDualEquiv_singularCohomologyMap_snd_addCircle_prod`),
and the cross summand $`[\mathbb{R} / \mathbb{Z}] \times H_1(Y_{\varphi}; \mathbb{Z})` is isotropic
for the intersection form ({name}`TauCeti.HomologicalOrientation`
{name (full := TauCeti.HomologicalOrientation.intersectionForm_eq_zero_of_eq_singularHomologyCrossBilinear_addCircle_prod)}`intersectionForm_eq_zero_of_eq_singularHomologyCrossBilinear_addCircle_prod`).
This file applies these facts to the classes that the count of pseudoholomorphic curves of
$`X_{\varphi}` uses.

* *Vertical periods.* The fiber form $`\omega_v` has zero period on the Poincaré dual of every class
  pulled back from $`Y_{\varphi}`
  ({forward}`TauCeti.SmoothMappingTorus.closedFormHomologyPeriod_verticalForm_secondPoincareDualEquiv`),
  since it has zero period on the cross summand ({name}`TauCeti.SmoothMappingTorus`
  {name (full := TauCeti.SmoothMappingTorus.closedFormHomologyPeriod_verticalForm_singularHomologyCrossBilinear_eq_zero)}`closedFormHomologyPeriod_verticalForm_singularHomologyCrossBilinear_eq_zero`).
  This is the hypothesis under which the configurations of embedded curves in a class consist of
  orbit tori
  ({name (scope := "TauCeti.Geometry.Symplectic.Manifold.Suspension.Cross.Configuration")}`TauCeti.SmoothMappingTorus.configurationCount_orbitTorus_eq`).
* *Orbit tori.* The embedded orbit tori $`(\mathbb{R} / \mathbb{Z}) \times \gamma` over closed
  orbits of the suspension flow have classes $`[\mathbb{R} / \mathbb{Z}] \times (-[\gamma])` in the
  cross summand, so any two of them, equal or not, have intersection number zero
  ({forward}`TauCeti.SmoothMappingTorus.intersectionForm_embeddedCurveClass_range_orbitTorus_eq_zero`).
  In particular they are square-zero tori, on which Taubes's count admits multiplicities above one.

The canonical class $`\kappa` of the suspension vanishes on the whole cross summand
({name}`TauCeti.SmoothMappingTorus`
{name (scope := "TauCeti.Geometry.Symplectic.Manifold.Suspension.CanonicalClass")}`TauCeti.SmoothMappingTorus.singularKronecker_suspensionCanonicalClass_eq_zero_of_eq_singularHomologyCrossBilinear`),
so a class $`A = \operatorname{PD}_X(\operatorname{pr}_2^* \psi)`, and the class of an orbit torus,
has index $`A \cdot A - \kappa \cdot A = 0`: the count in such a class carries no point constraints.

## References

* C. H. Taubes, _Counting pseudo-holomorphic submanifolds in dimension 4_, J. Differential Geom.
  44 (1996), 818–893 (square-zero tori and their multiplicities).
* Eleny-Nicoleta Ionel and Thomas H. Parker, _Gromov invariants and symplectic maps_,
  Mathematische Annalen 314 (1999), 127–158 (pseudoholomorphic tori over periodic orbits in
  $`S^1 \times Y_{\varphi}`).
* A. Hatcher, _Algebraic Topology_, Section 3.3 (Poincaré duality and cap products).
-/

public section

noncomputable section

open Function Module Set CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

namespace TauCeti.SmoothMappingTorus

/-! ### The vertical period of a Poincaré dual -/

section Vertical

-- The cap product is developed over a commutative ring `k`, with the linear structure of
-- `ModuleCat k`; for `k = ℤ`, instance search would otherwise find the `ℤ`-linear structure
-- `Linear.preadditiveIntLinear` of a preadditive category instead.
attribute [local instance 1100] ModuleCat.instLinear

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M] [CompactSpace M]
  {φ : M ≃ₘ⟮I, I⟯ M} {σ : SmoothTwoForm I M} {hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [ChartedSpace F (SmoothMappingTorus φ)]
  [ChartedSpace (ℝ × F) (UnitAddCircle × SmoothMappingTorus φ)]
  (oN : HomologicalOrientation (SmoothMappingTorus φ) F 3) (hN : finrank ℝ F = 3)

/-- *$`\omega_v` has zero period on the Poincaré dual of a pulled-back class.* For a homological
orientation of the closed three-manifold $`Y_{\varphi}` and the product orientation of
$`X_{\varphi} = (\mathbb{R} / \mathbb{Z}) \times Y_{\varphi}`, the fiber form $`\omega_v` has zero
period on the Poincaré dual $`\operatorname{PD}_X(\operatorname{pr}_2^* \psi)` of every class
$`\psi \in H^2(Y_{\varphi}; \mathbb{Z})`. -/
theorem closedFormHomologyPeriod_verticalForm_secondPoincareDualEquiv (hσc : σ.IsClosed)
    (ψ : (TopCat.of (SmoothMappingTorus φ)).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
      (𝟙_ (ModuleCat.{0} ℤ)) 2) :
    closedFormHomologyPeriod (verticalForm hσ hσc)
      ((uliftIntHomologyIso (TopCat.of (UnitAddCircle × SmoothMappingTorus φ)) 2).hom.hom
        ((HomologicalOrientation.prod (by simp)
          ((-AddCircle.orientation 1).toHomologicalOrientation (by simp : finrank ℝ ℝ = 0 + 1))
            oN).secondPoincareDualEquiv (by rw [finrank_prod, hN]; simp) rfl
          (TopCat.singularCohomologyMap (TopCat.ofHom
            (ContinuousMap.snd : C(UnitAddCircle × SmoothMappingTorus φ, SmoothMappingTorus φ)))
              2 ψ))) = 0 := by
  rw [oN.uliftIntHomologyIso_hom_secondPoincareDualEquiv_singularCohomologyMap_snd_addCircle_prod
    hN]
  exact closedFormHomologyPeriod_verticalForm_singularHomologyCrossBilinear_eq_zero hσc rfl
    one_ne_zero _ _

end Vertical

/-! ### Orbit tori are isotropic -/

section OrbitTorus

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M] [CompactSpace M]
  {φ : M ≃ₘ⟮I, I⟯ M}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [ChartedSpace F (SmoothMappingTorus φ)]
  [ChartedSpace (ℝ × F) (UnitAddCircle × SmoothMappingTorus φ)]
  (oN : HomologicalOrientation (SmoothMappingTorus φ) F 3) (hN : finrank ℝ F = 3)

/-- *Orbit tori are isotropic.* For a homological orientation of the closed three-manifold
$`Y_{\varphi}` and the product orientation of
$`X_{\varphi} = (\mathbb{R} / \mathbb{Z}) \times Y_{\varphi}`, let {lean}`x` and {lean}`x'` be
periodic points of {lean}`φ` of least periods $`d, d' > 0`, and let {lean}`J` be an almost complex
structure on $`X_{\varphi}` sending $`\partial_s` to the suspension vector field $`T` along both
orbit tori. Then the classes of the embedded {lean}`J`-holomorphic orbit tori
$`(\mathbb{R} / \mathbb{Z}) \times \gamma` and $`(\mathbb{R} / \mathbb{Z}) \times \gamma'` have
intersection number zero. For $`x = x'` this says that an orbit torus has square zero. -/
theorem intersectionForm_embeddedCurveClass_range_orbitTorus_eq_zero {d d' : ℕ} {x x' : M}
    (hx : IsPeriodicPt φ d x) (hx' : IsPeriodicPt φ d' x') [Fact (0 < (d : ℝ))]
    [Fact (0 < (d' : ℝ))] (hmin : minimalPeriod φ x = d) (hmin' : minimalPeriod φ x' = d')
    {J : SmoothAlmostComplexStructure (𝓘(ℝ).prod (𝓘(ℝ).prod I))
      (UnitAddCircle × SmoothMappingTorus φ)}
    (hJ : ∀ y ∈ range (orbitTorus φ hx) ∪ range (orbitTorus φ hx'),
      J y ((Manifold.tangentSpaceProdEquiv y).symm ((1 : ℝ), 0)) =
        (Manifold.tangentSpaceProdEquiv y).symm ((0 : ℝ), timeVectorField φ y.2)) :
    (HomologicalOrientation.prod (by simp)
      ((-AddCircle.orientation 1).toHomologicalOrientation (by simp : finrank ℝ ℝ = 0 + 1))
        oN).intersectionForm (by rw [finrank_prod, hN]; simp) rfl
      (embeddedCurveClass J (range (orbitTorus φ hx)))
      (embeddedCurveClass J (range (orbitTorus φ hx'))) = 0 :=
  -- Read with chain coefficients `ℤ`, the class of each orbit torus is `[ℝ / ℤ] × (-[γ])`.
  HomologicalOrientation.intersectionForm_eq_zero_of_eq_singularHomologyCrossBilinear_addCircle_prod
    oN hN (c := -closedOrbitHomologyClass hx) (c' := -closedOrbitHomologyClass hx')
    ((uliftIntHomologyIso_embeddedCurveClass_range_orbitTorus hx hmin
      fun y hy ↦ hJ y (Or.inl hy)).trans (by rw [orbitTorusHomologyClass_def, map_neg]))
    ((uliftIntHomologyIso_embeddedCurveClass_range_orbitTorus hx' hmin'
      fun y hy ↦ hJ y (Or.inr hy)).trans (by rw [orbitTorusHomologyClass_def, map_neg]))

end OrbitTorus

end TauCeti.SmoothMappingTorus
