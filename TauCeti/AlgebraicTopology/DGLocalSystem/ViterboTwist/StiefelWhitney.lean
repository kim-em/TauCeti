/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker.ModTwo
public import TauCeti.AlgebraicTopology.DGLocalSystem.ViterboTwist.Basic
public import TauCeti.Topology.VectorBundle.Projectivization.StiefelWhitney
public import TauCeti.Topology.VectorBundle.Riemannian.WithFiberMetric
import scripts.DocRoles

set_option doc.verso true

/-!
# The Viterbo twist of the second Stiefel–Whitney class of the tangent bundle

Let $`M` be a compact $`C^1` manifold of dimension $`d`, modelled on a real normed space $`E`
without boundary, and $`R` a commutative ring. The Viterbo isomorphism with DG coefficients for the
cotangent bundle of $`M` identifies symplectic homology with the homology of the free loop space
$`\mathcal{L}M` twisted by the degree-zero rank-one local system

$`\eta_0 = \sigma \otimes \operatorname{ev}_0^*(o_M^{-1}) \otimes \operatorname{ev}_0^*(o_M^{-w})`

of Barraud–Damian–Humilière–Oancea (§§1.5 and 4.1), where a loop of free loops $`\Lambda` acts on
$`\sigma` by $`(-1)^{\langle w_2(TM), a \rangle}` for the class $`a \in H_2(M; \mathbb{Z})` of the
torus that $`\Lambda` sweeps out. The twist {name}`TauCeti.RankOneLocalSystem.viterboTwist` applied
to $`R`, the dimension hypothesis hd and $`c` is this local system for an arbitrary additive map
$`c \colon H_2(M; \mathbb{Z}) \to \mathbb{Z}/2` in place of the pairing with $`w_2(TM)`. This file
takes for $`c` the pairing $`\langle w_2(TM), \rho(-) \rangle` ({name}`TopCat.modTwoKronecker`) of
the second Stiefel–Whitney class of the tangent bundle ({name}`TauCeti.stiefelWhitneyClass`) with
the reductions modulo two of integral classes, and so constructs $`\eta_0` itself
({forward}`TauCeti.RankOneLocalSystem.stiefelWhitneyViterboTwist`).

The Stiefel–Whitney classes are defined for bundles with fibre inner products. The tangent bundle
carries none of its own, so they are formed with a continuous Riemannian metric $`g`, through the
copy {name}`TauCeti.WithFiberMetric` $`g` of the tangent bundle on which $`g` is the inner product,
and with an auxiliary model space $`V` for the projectivization, as for
{name}`TauCeti.stiefelWhitneyClass`. Such a metric exists on every compact manifold
({name (scope := "TauCeti.Topology.VectorBundle.Riemannian.Existence")}`TauCeti.nonempty_continuousRiemannianMetric`).

On top of the laws of {name}`TauCeti.RankOneLocalSystem.viterboTwist`, which apply through
{forward}`TauCeti.RankOneLocalSystem.stiefelWhitneyViterboTwist_def`:

* a loop of free loops acts by $`(-1)^{\langle w_2(TM), \rho(a) \rangle}` times its action on the
  orientation part ({forward}`TauCeti.RankOneLocalSystem.stiefelWhitneyViterboTwist_ρ_apply`), and
  trivially when it rotates a loop around itself
  ({forward}`TauCeti.RankOneLocalSystem.stiefelWhitneyViterboTwist_ρ_rotationLoop`);
* the twist is its own inverse and is defined over $`\mathbb{Z}`
  ({forward}`TauCeti.RankOneLocalSystem.inv_stiefelWhitneyViterboTwist`,
  {forward}`TauCeti.RankOneLocalSystem.mapRingHom_stiefelWhitneyViterboTwist`);
* along the constant loops the twist is the orientation local system, $`i_M^* \eta_0 = o_M`
  ({forward}`TauCeti.RankOneLocalSystem.pullback_constMap_stiefelWhitneyViterboTwist`);
* when $`w_2(TM) = 0`, in particular in dimension at most one, where the tangent bundle has rank
  below two, the twist is its orientation part
  ({forward}`TauCeti.RankOneLocalSystem.stiefelWhitneyViterboTwist_eq_viterboOrientationTwist`,
  {forward (full := TauCeti.RankOneLocalSystem.stiefelWhitneyViterboTwist_eq_viterboOrientationTwist_of_finrank_le_one)}`RankOneLocalSystem.stiefelWhitneyViterboTwist_eq_viterboOrientationTwist_of_finrank_le_one`);
* on an orientable manifold it is trivial exactly when $`w_2(TM)` vanishes on the torus classes, or
  $`2 = 0` in $`R`
  ({forward}`TauCeti.HomologicalOrientation.stiefelWhitneyViterboTwist_eq_one_iff`). So it is
  trivial on an orientable spin manifold, where $`w_2(TM) = 0`
  ({forward}`TauCeti.HomologicalOrientation.stiefelWhitneyViterboTwist_eq_one`), and on every
  orientable manifold of dimension at most one, such as the circle
  ({forward}`TauCeti.HomologicalOrientation.stiefelWhitneyViterboTwist_eq_one_of_finrank_le_one`);
* at a constant loop of an orientable manifold it is trivial exactly when $`w_2(TM)` vanishes on the
  spherical classes, the Hurewicz images of $`\pi_2(M)`, or $`2 = 0` in $`R`
  ({forward}`TauCeti.HomologicalOrientation.stiefelWhitneyViterboTwist_const_eq_one_iff`): on the
  component of the contractible loops $`\eta_0` sees $`w_2(TM)` only through the spheres in $`M`.

## Main definitions

* {forward}`TauCeti.RankOneLocalSystem.stiefelWhitneyViterboTwist` applied to $`R`, hd, $`g`, $`V`
  and γ: the degree-zero Viterbo twist
  $`\eta_0 = \sigma \otimes \operatorname{ev}_0^*(o_M^{-1}) \otimes \operatorname{ev}_0^*(o_M^{-w})`
  on the free loop space based at $`\gamma`, with $`\sigma` the torus sign of
  $`\langle w_2(TM), \rho(-) \rangle`.

## Main results

* {forward}`TauCeti.RankOneLocalSystem.stiefelWhitneyViterboTwist_ρ_apply`: the action of a loop of
  free loops.
* {forward}`TauCeti.RankOneLocalSystem.pullback_constMap_stiefelWhitneyViterboTwist`:
  $`i_M^* \eta_0 = o_M`.
* {forward (full := TauCeti.RankOneLocalSystem.stiefelWhitneyViterboTwist_eq_viterboOrientationTwist_of_finrank_le_one)}`RankOneLocalSystem.stiefelWhitneyViterboTwist_eq_viterboOrientationTwist_of_finrank_le_one`:
  in dimension at most one the twist is its orientation part.
* {forward}`TauCeti.HomologicalOrientation.stiefelWhitneyViterboTwist_eq_one_iff`: on an orientable
  manifold the twist is trivial exactly when $`w_2(TM)` vanishes on the torus classes or $`2 = 0`.
* {forward}`TauCeti.HomologicalOrientation.stiefelWhitneyViterboTwist_eq_one`: it is trivial on an
  orientable manifold with $`w_2(TM) = 0`.
* {forward}`TauCeti.HomologicalOrientation.stiefelWhitneyViterboTwist_const_eq_one_iff`: at a
  constant loop of an orientable manifold it is trivial exactly when $`w_2(TM)` vanishes on the
  spherical classes or $`2 = 0`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §§1.5 and 4.1.
* M. Abouzaid, _Symplectic cohomology and Viterbo's theorem_, in *Free loop spaces in geometry and
  topology*, IRMA Lect. Math. Theor. Phys. 24, EMS (2015), §§5–6.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Module Bundle
open scoped Manifold

namespace TauCeti

open MooreFreeLoopSpace

variable {M E : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) 1 M] {d : ℕ}
  (R : Type*) [CommRing R] (hd : finrank ℝ E = d)
  (g : ContinuousRiemannianMetric E (TangentSpace 𝓘(ℝ, E) : M → Type))
  (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [Fact (finrank ℝ V = finrank ℝ E)]

namespace RankOneLocalSystem

/-- The *degree-zero Viterbo twist*
$`\eta_0 = \sigma \otimes \operatorname{ev}_0^*(o_M^{-1}) \otimes \operatorname{ev}_0^*(o_M^{-w})`
of a compact $`C^1` manifold {lean}`M`, on its free loop space based at a free loop {lean}`γ`: the
Viterbo twist {name}`TauCeti.RankOneLocalSystem.viterboTwist` of the pairing
$`\langle w_2(TM), \rho(-) \rangle \colon H_2(M; \mathbb{Z}) \to \mathbb{Z}/2` of the second
Stiefel–Whitney class of the tangent bundle with the reductions modulo two of integral classes. The
Stiefel–Whitney class is that of the tangent bundle carrying the continuous Riemannian metric
{lean}`g`, with the auxiliary model space {lean}`V` for its projectivization. -/
def stiefelWhitneyViterboTwist (γ : MooreFreeLoopSpace M) :
    RankOneLocalSystem (MooreFreeLoopSpace M) γ R :=
  viterboTwist R hd
    ((TopCat.of M).modTwoKronecker 2 (stiefelWhitneyClass E (WithFiberMetric g) V 2)) γ

variable {R}

theorem stiefelWhitneyViterboTwist_def (γ : MooreFreeLoopSpace M) :
    stiefelWhitneyViterboTwist R hd g V γ = viterboTwist R hd
      ((TopCat.of M).modTwoKronecker 2 (stiefelWhitneyClass E (WithFiberMetric g) V 2)) γ :=
  (rfl)

/-- *The action on the Viterbo twist*: a Moore loop {lean}`Λ` of free loops acts by
$`(-1)^{\langle w_2(TM), \rho(a) \rangle}`, read in $`R^x`, where $`a` is the torus class of
{lean}`Λ`, times its action on the orientation part
$`\operatorname{ev}_0^*(o_M^{-1}) \otimes \operatorname{ev}_0^*(o_M^{-w})`. -/
theorem stiefelWhitneyViterboTwist_ρ_apply (γ : MooreFreeLoopSpace M)
    (Λ : MooreLoopSpace (MooreFreeLoopSpace M) γ) :
    (stiefelWhitneyViterboTwist R hd g V γ).ρ Λ =
      Units.map (Int.castRingHom R).toMonoidHom
          ((-1 : ℤˣ) ^ (TopCat.of M).modTwoKronecker 2
            (stiefelWhitneyClass E (WithFiberMetric g) V 2)
            (γ.torusClassHom (Additive.ofMul (MooreLoopSpace.fundamentalGroupHom γ Λ)))) *
        (viterboOrientationTwist R hd γ).ρ Λ := by
  rw [stiefelWhitneyViterboTwist_def, viterboTwist_ρ_apply, torusSign_ρ_apply]

/-- *The Viterbo twist is trivial along the rotation of every loop*: rotating a loop once around
itself sweeps out a torus that factors through the circle, on whose class $`w_2(TM)` vanishes, and
the orientation part is trivial along it. -/
@[simp]
theorem stiefelWhitneyViterboTwist_ρ_rotationLoop (γ : MooreFreeLoopSpace M) :
    (stiefelWhitneyViterboTwist R hd g V γ).ρ γ.rotationLoop = 1 :=
  viterboTwist_ρ_rotationLoop hd _ γ

/-- *The Viterbo twist is its own inverse.* -/
@[simp]
theorem inv_stiefelWhitneyViterboTwist (γ : MooreFreeLoopSpace M) :
    (stiefelWhitneyViterboTwist R hd g V γ)⁻¹ = stiefelWhitneyViterboTwist R hd g V γ :=
  inv_viterboTwist hd _ γ

/-- *The Viterbo twist is defined over $`\mathbb{Z}`*: extending its coefficients along a ring
homomorphism {lean}`φ : R →+* R'` gives the Viterbo twist with coefficients in {lean}`R'`. -/
@[simp]
theorem mapRingHom_stiefelWhitneyViterboTwist {R' : Type*} [CommRing R'] (φ : R →+* R')
    (γ : MooreFreeLoopSpace M) :
    mapRingHom φ (stiefelWhitneyViterboTwist R hd g V γ) =
      stiefelWhitneyViterboTwist R' hd g V γ :=
  mapRingHom_viterboTwist hd _ φ γ

/-- *Along the constant loops the Viterbo twist is the orientation local system*:
$`i_M^* \eta_0 = o_M`. -/
@[simp]
theorem pullback_constMap_stiefelWhitneyViterboTwist (x : M) :
    pullback (constMap M) (constMap_apply x) (stiefelWhitneyViterboTwist R hd g V (const x)) =
      orientation R hd x :=
  pullback_constMap_viterboTwist hd _ x

/-- *When $`w_2(TM) = 0` the Viterbo twist is its orientation part*
$`\operatorname{ev}_0^*(o_M^{-1}) \otimes \operatorname{ev}_0^*(o_M^{-w})`: the torus sign of the
zero pairing is trivial. -/
theorem stiefelWhitneyViterboTwist_eq_viterboOrientationTwist
    (hw : stiefelWhitneyClass E (WithFiberMetric g) V 2 = 0) (γ : MooreFreeLoopSpace M) :
    stiefelWhitneyViterboTwist R hd g V γ = viterboOrientationTwist R hd γ := by
  rw [stiefelWhitneyViterboTwist_def, hw, map_zero, viterboTwist_zero]

/-- *In dimension at most one the Viterbo twist is its orientation part*: the tangent bundle has
rank below two, so $`w_2(TM) = 0`. -/
theorem stiefelWhitneyViterboTwist_eq_viterboOrientationTwist_of_finrank_le_one
    (hE : finrank ℝ E ≤ 1) (γ : MooreFreeLoopSpace M) :
    stiefelWhitneyViterboTwist R hd g V γ = viterboOrientationTwist R hd γ :=
  stiefelWhitneyViterboTwist_eq_viterboOrientationTwist hd g V
    (stiefelWhitneyClass_eq_zero_of_finrank_lt (by omega)) γ

end RankOneLocalSystem

namespace HomologicalOrientation

open RankOneLocalSystem

variable {R}

/-- *On an orientable manifold the Viterbo twist is trivial exactly when $`w_2(TM)` vanishes on the
torus classes at {lean}`γ`, or $`2 = 0` in {lean}`R`*: the orientation part is trivial, so the twist
is the torus sign of $`\langle w_2(TM), \rho(-) \rangle`. -/
theorem stiefelWhitneyViterboTwist_eq_one_iff (o : HomologicalOrientation M E d)
    (γ : MooreFreeLoopSpace M) :
    stiefelWhitneyViterboTwist R hd g V γ = 1 ↔
      (∀ a, (TopCat.of M).modTwoKronecker 2 (stiefelWhitneyClass E (WithFiberMetric g) V 2)
        (γ.torusClassHom (Additive.ofMul a)) = 0) ∨ (2 : R) = 0 := by
  rw [stiefelWhitneyViterboTwist_def, o.viterboTwist_eq_one_iff]

/-- *On an orientable spin manifold the Viterbo twist is trivial*: an orientable manifold with
$`w_2(TM) = 0` has $`\eta_0 = 1`. -/
theorem stiefelWhitneyViterboTwist_eq_one (o : HomologicalOrientation M E d)
    (hw : stiefelWhitneyClass E (WithFiberMetric g) V 2 = 0) (γ : MooreFreeLoopSpace M) :
    stiefelWhitneyViterboTwist R hd g V γ = 1 := by
  rw [stiefelWhitneyViterboTwist_eq_viterboOrientationTwist hd g V hw,
    o.viterboOrientationTwist_eq_one R hd]

/-- *On an orientable manifold of dimension at most one the Viterbo twist is trivial*, as on the
circle. -/
theorem stiefelWhitneyViterboTwist_eq_one_of_finrank_le_one (o : HomologicalOrientation M E d)
    (hE : finrank ℝ E ≤ 1) (γ : MooreFreeLoopSpace M) :
    stiefelWhitneyViterboTwist R hd g V γ = 1 :=
  o.stiefelWhitneyViterboTwist_eq_one hd g V
    (stiefelWhitneyClass_eq_zero_of_finrank_lt (by omega)) γ

/-- *At a constant loop of an orientable manifold the Viterbo twist sees only the spherical
classes*: the twist based at the constant loop at {lean}`x` is trivial exactly when $`w_2(TM)`
vanishes on the Hurewicz images of $`\pi_2(M, x)`, or $`2 = 0` in {lean}`R`. -/
theorem stiefelWhitneyViterboTwist_const_eq_one_iff (o : HomologicalOrientation M E d) (x : M) :
    stiefelWhitneyViterboTwist R hd g V (const x) = 1 ↔
      (∀ a : HomotopyGroup (Fin 2) M x,
        (TopCat.of M).modTwoKronecker 2 (stiefelWhitneyClass E (WithFiberMetric g) V 2)
          (HomotopyGroup.hurewiczIntHom M x 1 (Additive.ofMul a)) = 0) ∨ (2 : R) = 0 := by
  rw [stiefelWhitneyViterboTwist_def, o.viterboTwist_eq_torusSign, torusSign_const_eq_one_iff]

end HomologicalOrientation

end TauCeti
