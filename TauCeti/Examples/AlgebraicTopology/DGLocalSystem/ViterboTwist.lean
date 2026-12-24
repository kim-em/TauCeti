/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.RealProjective.Orientation
public import TauCeti.AlgebraicTopology.DGLocalSystem.ViterboTwist.Basic
public import TauCeti.AlgebraicTopology.Singular.Sphere
public import TauCeti.Geometry.Manifold.Orientation.Sphere.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Checks of the degree-zero Viterbo twist on $`\mathbb{RP}^2` and on the circle

Let $`M` be a manifold and $`c : H_2(M; \mathbb{Z}) \to \mathbb{Z}/2` an additive map, for instance
the pairing with the second Stiefel–Whitney class. The degree-zero Viterbo twist
$`\eta_0 = \sigma_c \otimes \operatorname{ev}_0^*(o_M^{-1}) \otimes \operatorname{ev}_0^*(o_M^{-w})`
of Barraud–Damian–Humilière–Oancea ({name}`TauCeti.RankOneLocalSystem.viterboTwist`) is a rank-one
local system on the free loop space of $`M`. This file checks it on the two examples of the source.

* *$`\mathbb{RP}^2`.* Every point of $`\mathbb{RP}^2 = \mathbb{P}(\mathbb{R}^3)`, written ℙ ℝ (Fin 3
  → ℝ) in Lean is the base point of a free loop $`\gamma` reversing the orientation
  ({forward}`TauCeti.Examples.ViterboTwist.exists_basepoint_eq_and_orientationSign_eq_neg_one`). On
  its component $`\eta_0 = \sigma_c`, $`\eta_0` acts trivially along the loop of free loops rotating
  $`\gamma` once around itself, while the factor $`\operatorname{ev}_0^* o` alone acts on it by
  $`-1`
  ({forward}`TauCeti.Examples.ViterboTwist.exists_viterboTwist_eq_torusSign_and_ρ_rotationLoop`): so
  the factor $`\operatorname{ev}_0^*(o^{-w})` is needed. On the component of the constant loops, by
  contrast, $`\eta_0` restricts to the orientation local system of $`\mathbb{RP}^2`, which is
  nontrivial over a ring in which $`2 \ne 0`
  ({forward}`TauCeti.Examples.ViterboTwist.pullback_constMap_viterboTwist_ne_one`). So on the
  nonorientable $`\mathbb{RP}^2` the twist is not the torus sign, unlike on an orientable manifold
  ({name}`TauCeti.HomologicalOrientation.viterboTwist_eq_torusSign`)
  ({forward}`TauCeti.Examples.ViterboTwist.viterboTwist_const_ne_torusSign`).
* *$`S^1`.* The circle is orientable and $`H_2(S^1; \mathbb{Z}) = 0`, so $`\eta_0` is trivial on
  every component of its free loop space, for every $`c` and every coefficient ring
  ({forward}`TauCeti.Examples.ViterboTwist.viterboTwist_circle_eq_one`).

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §§1.5 and 4.1.
-/

public section

noncomputable section

open CategoryTheory Limits Module
open scoped LinearAlgebra.Projectivization

namespace TauCeti

namespace Examples.ViterboTwist

open MooreFreeLoopSpace RankOneLocalSystem

/-! ### The real projective plane -/

section RealProjectivePlane

/-- `ℝℙ²` as a manifold of dimension `2`. -/
local notation "hd₂" => finrank_fin_fun ℝ (n := 2)

variable (R : Type*) [CommRing R]
  (c : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
    (ModuleCat.of ℤ ℤ)).obj (TopCat.of (ℙ ℝ (Fin 3 → ℝ))) →+ ZMod 2)

/-- Every point of $`\mathbb{RP}^2` is the base point of a free loop reversing the orientation. -/
theorem exists_basepoint_eq_and_orientationSign_eq_neg_one (x : ℙ ℝ (Fin 3 → ℝ)) :
    ∃ γ : MooreFreeLoopSpace (ℙ ℝ (Fin 3 → ℝ)),
      γ.basepoint = x ∧ orientationSign hd₂ γ = -1 := by
  obtain ⟨g, hg⟩ := (RealProjectiveSpace.bijective_orientationCharacter_projectivization
    (N := 2) even_two two_ne_zero x).2 (-1)
  obtain ⟨δ, rfl⟩ := MooreLoopSpace.fundamentalGroupHom_surjective x g
  refine ⟨δ.toFreeLoop, δ.basepoint_toFreeLoop, ?_⟩
  rw [orientationSign_def, ← hg]
  exact MooreLoopSpace.apply_fundamentalGroupHom_congr _ <| by
    rw [toMoorePath_toMooreLoop, MooreLoopSpace.toMoorePath_toFreeLoop]

/-- *The Viterbo twist on the orientation-reversing loops of $`\mathbb{RP}^2`.* Every point of
$`\mathbb{RP}^2` is the base point of a free loop $`\gamma` on whose component the Viterbo twist is
the torus sign $`\sigma_c`, and along whose rotation the twist acts trivially, while the pullback
$`\operatorname{ev}_0^* o` of the orientation local system acts on it by $`-1`. -/
theorem exists_viterboTwist_eq_torusSign_and_ρ_rotationLoop (x : ℙ ℝ (Fin 3 → ℝ)) :
    ∃ γ : MooreFreeLoopSpace (ℙ ℝ (Fin 3 → ℝ)), γ.basepoint = x ∧
      viterboTwist R hd₂ c γ = torusSign R c γ ∧
      (viterboTwist R hd₂ c γ).ρ γ.rotationLoop = 1 ∧
      (pullback (basepointMap _) (basepointMap_apply γ)
        (orientation R hd₂ γ.basepoint)).ρ γ.rotationLoop = -1 := by
  obtain ⟨γ, hx, hγ⟩ := exists_basepoint_eq_and_orientationSign_eq_neg_one x
  refine ⟨γ, hx, viterboTwist_eq_torusSign_of_orientationSign_ne_one _ c
    (hγ.trans_ne (by decide)), viterboTwist_ρ_rotationLoop _ c γ, ?_⟩
  rw [pullback_basepointMap_orientation_ρ_rotationLoop, hγ]
  exact Units.ext (by simp)

/-- *Along the constant loops of $`\mathbb{RP}^2` the Viterbo twist is nontrivial*, over a ring in
which $`2 \ne 0`: there it restricts to the orientation local system of the nonorientable
$`\mathbb{RP}^2`. -/
theorem pullback_constMap_viterboTwist_ne_one (h2 : (2 : R) ≠ 0) (x : ℙ ℝ (Fin 3 → ℝ)) :
    pullback (constMap _) (constMap_apply x) (viterboTwist R hd₂ c (const x)) ≠
      1 := by
  rw [pullback_constMap_viterboTwist, Ne, orientation_eq_one_iff_orientationCharacter_eq_one h2,
    RealProjectiveSpace.orientationCharacter_projectivization_eq_one_iff]
  decide

/-- *On $`\mathbb{RP}^2` the Viterbo twist is not the torus sign*, over a ring in which $`2 \ne 0`:
they differ on the component of the constant loops, where the torus sign is trivial and the twist is
the orientation local system. -/
theorem viterboTwist_const_ne_torusSign (h2 : (2 : R) ≠ 0) (x : ℙ ℝ (Fin 3 → ℝ)) :
    viterboTwist R hd₂ c (const x) ≠ torusSign R c (const x) := fun h ↦
  pullback_constMap_viterboTwist_ne_one R c h2 x (by rw [h, pullback_constMap_torusSign])

end RealProjectivePlane

/-! ### The circle -/

section Circle

attribute [local instance] finrank_real_complex_fact'

/-- The circle as a manifold of dimension `1`. -/
local notation "hd₁" => finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)

/-- *The Viterbo twist of the circle is trivial*, on every component of its free loop space, for
every additive map $`c : H_2(S^1; \mathbb{Z}) \to \mathbb{Z}/2` and every coefficient ring: the
circle is orientable, and $`H_2(S^1; \mathbb{Z}) = 0`. -/
theorem viterboTwist_circle_eq_one (R : Type*) [CommRing R]
    (c : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of (Metric.sphere (0 : ℂ) 1)) →+ ZMod 2)
    (γ : MooreFreeLoopSpace (Metric.sphere (0 : ℂ) 1)) :
    viterboTwist R hd₁ c γ = 1 := by
  have : Subsingleton (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of (Metric.sphere (0 : ℂ) 1))) :=
    ModuleCat.subsingleton_of_isZero <|
      (ContinuousMap.HomotopyEquiv.refl _).isZero_singularHomology_of_sphere_of_ne
        (ModuleCat.of ℤ ℤ) (n := 1) Complex.finrank_real_complex two_ne_zero (by decide)
  exact ((Complex.orientation.sphereOrientation.toHomologicalOrientation
    hd₁).viterboTwist_eq_one_iff hd₁ c γ).2
      (.inl fun g ↦ by rw [Subsingleton.elim (γ.torusClassHom (Additive.ofMul g)) 0, map_zero])

end Circle

end Examples.ViterboTwist

end TauCeti
