/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Kronecker.ModTwo
public import TauCeti.AlgebraicTopology.DGLocalSystem.ViterboTwist.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.StiefelWhitney
import scripts.DocRoles

set_option doc.verso true

/-!
# The Viterbo twist of a manifold

Let $`M` be a compact $`C^1` manifold of dimension $`d`, modelled on $`E`, with a continuous
Riemannian metric $`g`. The degree-zero twist of the Viterbo isomorphism with DG coefficients for
the cotangent bundle of $`M` (Barraud–Damian–Humilière–Oancea, §§1.5 and 4.1) is the rank-one local
system

$`\eta_0 = \sigma \otimes \operatorname{ev}_0^*(o_M^{-1}) \otimes \operatorname{ev}_0^*(o_M^{-w})`

on the free loop space $`\mathcal{L}M`, where a loop $`\Lambda` of free loops acts on $`\sigma` by
the sign $`(-1)^{\langle w_2(TM), a \rangle}` for the class $`a \in H_2(M; \mathbb{Z})` of the torus
it sweeps out. It is the twist {name}`TauCeti.RankOneLocalSystem.viterboTwist` of the additive map
$`c = \langle w_2(TM), \rho\, - \rangle : H_2(M; \mathbb{Z}) \to \mathbb{Z}/2`, the evaluation
({name}`TopCat.modTwoKronecker`) of the second Stiefel–Whitney class of the tangent bundle
({name}`TauCeti.tangentStiefelWhitneyClass`) on the reductions modulo two of integral classes
({forward}`TauCeti.RankOneLocalSystem.tangentViterboTwist`). The Stiefel–Whitney class, and so the
twist, is computed with the metric $`g`, but does not depend on it: any two continuous Riemannian
metrics give the same $`w_2(TM)` ({name}`TauCeti.tangentStiefelWhitneyClass_eq`), hence the same
twist ({forward}`TauCeti.RankOneLocalSystem.tangentViterboTwist_eq`), so $`\eta_0` involves no
choice of metric.

* A loop $`\Lambda` of free loops acts on $`\eta_0` by $`(-1)^{\langle w_2(TM), \rho a \rangle}`
  times its action on the orientation part, $`a` its torus class
  ({forward}`TauCeti.RankOneLocalSystem.tangentViterboTwist_ρ_apply`).
* Along the constant loops the twist is the orientation local system, $`i_M^* \eta_0 = o_M`
  ({forward}`TauCeti.RankOneLocalSystem.pullback_constMap_tangentViterboTwist`). It is trivial along
  the rotation of every loop, it is its own inverse, and it is defined over $`\mathbb{Z}`
  ({forward}`TauCeti.RankOneLocalSystem.tangentViterboTwist_ρ_rotationLoop`,
  {forward}`TauCeti.RankOneLocalSystem.inv_tangentViterboTwist`,
  {forward}`TauCeti.RankOneLocalSystem.mapRingHom_tangentViterboTwist`).
* When $`w_2(TM) = 0` the sign $`\sigma` is trivial and $`\eta_0` is its orientation part
  ({forward}`TauCeti.RankOneLocalSystem.tangentViterboTwist_eq_viterboOrientationTwist`). This is so
  in dimension at most one
  ({forward}`TauCeti.RankOneLocalSystem.tangentViterboTwist_eq_viterboOrientationTwist_of_finrank_lt_two`)
  and when the tangent bundle has a continuous orthonormal frame
  ({forward (full := TauCeti.RankOneLocalSystem.tangentViterboTwist_eq_viterboOrientationTwist_of_linearIsometryEquiv)}`RankOneLocalSystem.tangentViterboTwist_eq_viterboOrientationTwist_of_linearIsometryEquiv`).
* On an orientable manifold the twist is trivial exactly when $`w_2(TM)` vanishes on the reductions
  of the torus classes, or $`2 = 0` in the coefficients
  ({forward}`TauCeti.HomologicalOrientation.tangentViterboTwist_eq_one_iff`). In particular it is
  trivial on an orientable manifold with $`w_2(TM) = 0`, for instance an orientable spin manifold
  ({forward}`TauCeti.HomologicalOrientation.tangentViterboTwist_eq_one`).

## Main definitions

* {forward}`TauCeti.RankOneLocalSystem.tangentViterboTwist`, applied to a coefficient ring $`R`, a
  proof that the model space has dimension $`d`, a metric $`g` and a free loop $`\gamma`: the
  degree-zero Viterbo twist $`\eta_0` of $`M` on the free loop space based at $`\gamma`.

## Main results

* {forward}`TauCeti.RankOneLocalSystem.tangentViterboTwist_eq`: $`\eta_0` does not depend on the
  metric.
* {forward}`TauCeti.RankOneLocalSystem.tangentViterboTwist_ρ_apply`: the action of a loop of free
  loops.
* {forward}`TauCeti.RankOneLocalSystem.pullback_constMap_tangentViterboTwist`:
  $`i_M^* \eta_0 = o_M`.
* {forward}`TauCeti.RankOneLocalSystem.tangentViterboTwist_eq_viterboOrientationTwist`: if
  $`w_2(TM) = 0`, then $`\eta_0` is its orientation part.
* {forward}`TauCeti.HomologicalOrientation.tangentViterboTwist_eq_one_iff`,
  {forward}`TauCeti.HomologicalOrientation.tangentViterboTwist_eq_one`: on an orientable manifold
  $`\eta_0` is trivial exactly when $`w_2(TM)` vanishes on the torus classes or $`2 = 0`, in
  particular when $`w_2(TM) = 0`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §§1.5 and 4.1.
* M. Abouzaid, _Symplectic cohomology and Viterbo's theorem_, in *Free loop spaces in geometry and
  topology*, IRMA Lect. Math. Theor. Phys. 24, EMS (2015), §§5–6.
-/

public section

noncomputable section

open Bundle Module
open scoped Manifold

namespace TauCeti

open MooreFreeLoopSpace

variable {M E : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) 1 M] {d : ℕ} (R : Type*) [CommRing R] (hd : finrank ℝ E = d)
  (g : ContinuousRiemannianMetric E (TangentSpace 𝓘(ℝ, E) : M → Type))

namespace RankOneLocalSystem

/-- The *degree-zero Viterbo twist*
$`\eta_0 = \sigma \otimes \operatorname{ev}_0^*(o_M^{-1}) \otimes \operatorname{ev}_0^*(o_M^{-w})`
of a compact $`C^1` manifold {lean}`M` on its free loop space, based at a free loop {lean}`γ`: the
Viterbo twist of the pairing
$`\langle w_2(TM), \rho\, - \rangle : H_2(M; \mathbb{Z}) \to \mathbb{Z}/2` of the second
Stiefel–Whitney class of the tangent bundle, computed with the continuous Riemannian metric
{lean}`g`, with integral classes. -/
def tangentViterboTwist (γ : MooreFreeLoopSpace M) :
    RankOneLocalSystem (MooreFreeLoopSpace M) γ R :=
  viterboTwist R hd ((TopCat.of M).modTwoKronecker 2 (tangentStiefelWhitneyClass g 2)) γ

variable {R}

theorem tangentViterboTwist_def (γ : MooreFreeLoopSpace M) :
    tangentViterboTwist R hd g γ =
      viterboTwist R hd ((TopCat.of M).modTwoKronecker 2 (tangentStiefelWhitneyClass g 2)) γ :=
  (rfl)

/-- *The Viterbo twist of a manifold does not depend on the metric*: any two continuous Riemannian
metrics {lean}`g` and {lean}`h` on $`TM` give the same twist, since they give the same $`w_2(TM)`.
-/
theorem tangentViterboTwist_eq
    (h : ContinuousRiemannianMetric E (TangentSpace 𝓘(ℝ, E) : M → Type))
    (γ : MooreFreeLoopSpace M) : tangentViterboTwist R hd g γ = tangentViterboTwist R hd h γ := by
  rw [tangentViterboTwist_def, tangentViterboTwist_def, tangentStiefelWhitneyClass_eq g h]

/-- *The action on the Viterbo twist of a manifold*: a Moore loop {lean}`Λ` of free loops acts by
$`(-1)^{\langle w_2(TM), \rho a \rangle}`, read in $`R^x`, times its action on the orientation part,
where $`a` is the torus class of {lean}`Λ` and $`\rho a` its reduction modulo two. -/
theorem tangentViterboTwist_ρ_apply (γ : MooreFreeLoopSpace M)
    (Λ : MooreLoopSpace (MooreFreeLoopSpace M) γ) :
    (tangentViterboTwist R hd g γ).ρ Λ =
      Units.map (Int.castRingHom R).toMonoidHom ((-1 : ℤˣ) ^
        (TopCat.of M).modTwoKronecker 2 (tangentStiefelWhitneyClass g 2)
          (γ.torusClassHom (Additive.ofMul (MooreLoopSpace.fundamentalGroupHom γ Λ)))) *
        (viterboOrientationTwist R hd γ).ρ Λ := by
  rw [tangentViterboTwist_def, viterboTwist_ρ_apply, torusSign_ρ_apply]

/-- *Along the constant loops the Viterbo twist of a manifold is its orientation local system*,
$`i_M^* \eta_0 = o_M`. -/
@[simp]
theorem pullback_constMap_tangentViterboTwist (x : M) :
    pullback (constMap M) (constMap_apply x) (tangentViterboTwist R hd g (const x)) =
      orientation R hd x :=
  pullback_constMap_viterboTwist hd _ x

/-- *The Viterbo twist of a manifold is trivial along the rotation of every loop.* -/
@[simp]
theorem tangentViterboTwist_ρ_rotationLoop (γ : MooreFreeLoopSpace M) :
    (tangentViterboTwist R hd g γ).ρ γ.rotationLoop = 1 :=
  viterboTwist_ρ_rotationLoop hd _ γ

/-- *The Viterbo twist of a manifold is its own inverse.* -/
@[simp]
theorem inv_tangentViterboTwist (γ : MooreFreeLoopSpace M) :
    (tangentViterboTwist R hd g γ)⁻¹ = tangentViterboTwist R hd g γ :=
  inv_viterboTwist hd _ γ

/-- *The Viterbo twist of a manifold is defined over $`\mathbb{Z}`*: extending its coefficients
along a ring homomorphism {lean}`φ : R →+* R'` gives the twist with coefficients in {lean}`R'`. -/
@[simp]
theorem mapRingHom_tangentViterboTwist {R' : Type*} [CommRing R'] (φ : R →+* R')
    (γ : MooreFreeLoopSpace M) :
    mapRingHom φ (tangentViterboTwist R hd g γ) = tangentViterboTwist R' hd g γ :=
  mapRingHom_viterboTwist hd _ φ γ

/-- *If $`w_2(TM) = 0`, the Viterbo twist of {lean}`M` is its orientation part*: the sign $`\sigma`
is trivial. -/
theorem tangentViterboTwist_eq_viterboOrientationTwist (h : tangentStiefelWhitneyClass g 2 = 0)
    (γ : MooreFreeLoopSpace M) : tangentViterboTwist R hd g γ = viterboOrientationTwist R hd γ := by
  rw [tangentViterboTwist_def, h, map_zero, viterboTwist_zero]

/-- *In dimension at most one the Viterbo twist is its orientation part*, since $`w_2(TM)`
vanishes above the dimension. -/
theorem tangentViterboTwist_eq_viterboOrientationTwist_of_finrank_lt_two (h : finrank ℝ E < 2)
    (γ : MooreFreeLoopSpace M) : tangentViterboTwist R hd g γ = viterboOrientationTwist R hd γ :=
  tangentViterboTwist_eq_viterboOrientationTwist hd g
    (tangentStiefelWhitneyClass_eq_zero_of_finrank_lt g h) γ

/-- *On a manifold whose tangent bundle has a continuous orthonormal frame, the Viterbo twist is
its orientation part*, since $`w_2(TM) = 0`. -/
theorem tangentViterboTwist_eq_viterboOrientationTwist_of_linearIsometryEquiv {F : Type}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (Φ : ∀ x : M, WithFiberMetric g x ≃ₗᵢ[ℝ] F)
    (hΦ : Continuous fun v : TotalSpace E (WithFiberMetric g) ↦ Φ v.proj v.snd)
    (γ : MooreFreeLoopSpace M) : tangentViterboTwist R hd g γ = viterboOrientationTwist R hd γ :=
  tangentViterboTwist_eq_viterboOrientationTwist hd g
    (tangentStiefelWhitneyClass_eq_zero_of_linearIsometryEquiv g Φ hΦ two_ne_zero) γ

end RankOneLocalSystem

namespace HomologicalOrientation

open RankOneLocalSystem

variable {R}

/-- *On an orientable manifold the Viterbo twist is trivial exactly when $`w_2(TM)` vanishes on the
reductions modulo two of the torus classes at {lean}`γ`, or $`2 = 0` in {lean}`R`.* -/
theorem tangentViterboTwist_eq_one_iff (o : HomologicalOrientation M E d)
    (γ : MooreFreeLoopSpace M) :
    tangentViterboTwist R hd g γ = 1 ↔
      (∀ a, (TopCat.of M).modTwoKronecker 2 (tangentStiefelWhitneyClass g 2)
        (γ.torusClassHom (Additive.ofMul a)) = 0) ∨ (2 : R) = 0 := by
  rw [tangentViterboTwist_def, o.viterboTwist_eq_one_iff]

/-- *On an orientable manifold with $`w_2(TM) = 0` the Viterbo twist is trivial*, for instance on
an orientable spin manifold. -/
theorem tangentViterboTwist_eq_one (o : HomologicalOrientation M E d)
    (h : tangentStiefelWhitneyClass g 2 = 0) (γ : MooreFreeLoopSpace M) :
    tangentViterboTwist R hd g γ = 1 := by
  rw [tangentViterboTwist_eq_viterboOrientationTwist hd g h, o.viterboOrientationTwist_eq_one R hd]

end HomologicalOrientation

end TauCeti
