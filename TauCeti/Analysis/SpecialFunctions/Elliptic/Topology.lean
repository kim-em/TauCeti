/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.LatticeClassification
public import TauCeti.AlgebraicGeometry.EllipticCurve.Projective.TopologicalAddGroup
import TauCeti.Algebra.Module.ZLattice.Quotient
import scripts.DocRoles

set_option doc.verso true

/-!
# Complex elliptic curves as topological groups

The map $`z \mapsto (\mathcal{P}(z), \mathcal{P}'(z)/2)`, extended to the identity at lattice
points, is continuous into the native projective points with their analytic topology. The local
holomorphic homogeneous coordinates already constructed at ordinary points and at infinity establish
continuity in both charts. In particular the junk values of the affine Weierstrass functions on the
lattice do not introduce discontinuities into the projective point map.

The point map descends to a continuous group isomorphism from the compact torus
$`\mathbb{C} / \Lambda` to the Hausdorff space $`E_{\Lambda}(\mathbb{C})`, which is therefore an
isomorphism of topological groups. Since every complex elliptic curve is a change of variables of
some $`E_{\Lambda}`, and changes of variables are homeomorphisms, the points of every complex
elliptic curve form a compact connected Hausdorff topological group.

## Main results

* {forward}`PeriodPair.exists_analyticAt_mk_eq_weierstrassPoint_toProjective`: the point map has
  local holomorphic nonsingular homogeneous coordinates.
* {forward}`PeriodPair.eventually_mk_eq_weierstrassPoint_toProjective`: near the lattice they are
  the coordinates $`[2 \mathcal{P} / \mathcal{P}' : 1 : 2 / \mathcal{P}']` of the chart at infinity.
* {forward}`PeriodPair.continuous_weierstrassPoint_toProjective`: the point map is continuous.
* {forward}`PeriodPair.weierstrassPointContinuousAddEquiv`:
  $`\mathbb{C} / \Lambda \simeq_{t+} E_\Lambda(\mathbb{C})`.
* {forward}`WeierstrassCurve.Projective.Point.instConnectedSpace`: the points of a complex elliptic
  curve form a connected space.

## References

* J. H. Silverman, _The Arithmetic of Elliptic Curves_, VI.3 and VI.5.
-/

public section

open WeierstrassCurve
open scoped Topology

namespace PeriodPair

/-- A nonsingular representative of the Weierstrass point {lean}`L.weierstrassPoint z` (as an affine
point) represents its projective point. -/
private theorem mk_eq_weierstrassPoint_toProjective (L : PeriodPair) {z : ℂ} {P : Fin 3 → ℂ}
    (hn : L.weierstrassCurve.toProjective.Nonsingular P)
    (hP : Projective.Point.toAffine L.weierstrassCurve.toProjective P = L.weierstrassPoint z) :
    Projective.Point.mk ((Projective.nonsingularLift_iff P).mpr hn) =
      (L.weierstrassPoint z).toProjective := by
  apply (Projective.Point.toAffineAddEquiv L.weierstrassCurve.toProjective).injective
  rw [Projective.Point.toAffineAddEquiv_toProjective, Projective.Point.toAffineAddEquiv_apply,
    Projective.Point.toAffineLift_eq, hP]

/-- Near every {lean}`z₀`, the projective point $`(\mathcal{P}(z), \mathcal{P}'(z) / 2)`, the point
at infinity for $`z \in \Lambda`, is the point of nonsingular homogeneous coordinates depending
holomorphically on $`z`. -/
theorem exists_analyticAt_mk_eq_weierstrassPoint_toProjective (L : PeriodPair) (z₀ : ℂ) :
    ∃ P : ℂ → Fin 3 → ℂ, AnalyticAt ℂ P z₀ ∧ ∀ᶠ z in 𝓝 z₀,
      ∃ h : L.weierstrassCurve.toProjective.Nonsingular (P z),
        Projective.Point.mk ((Projective.nonsingularLift_iff (P z)).mpr h) =
          (L.weierstrassPoint z).toProjective := by
  obtain ⟨P, hP, h⟩ := L.exists_analyticAt_toAffine_eq_weierstrassPoint z₀
  exact ⟨P, hP, h.mono fun z hz ↦ ⟨hz.1, L.mk_eq_weierstrassPoint_toProjective hz.1 hz.2⟩⟩

/-- Near a lattice point {lean}`l₀`, the Weierstrass point map (the affine point
$`(\mathcal{P}(z), \mathcal{P}'(z) / 2)` off the lattice, and the point at infinity on it) has the
nonsingular homogeneous coordinates
$`[2 \mathcal{P}(z) / \mathcal{P}'(z) : 1 : 2 / \mathcal{P}'(z)]` of the chart at infinity. -/
theorem eventually_mk_eq_weierstrassPoint_toProjective (L : PeriodPair) {l₀ : ℂ}
    (hl₀ : l₀ ∈ L.lattice) :
    ∀ᶠ z in 𝓝 l₀, ∃ h : L.weierstrassCurve.toProjective.Nonsingular
        ![2 * (℘[L] z / ℘'[L] z), 1, 2 * (℘'[L] z)⁻¹],
      Projective.Point.mk ((Projective.nonsingularLift_iff _).mpr h) =
        (L.weierstrassPoint z).toProjective :=
  (L.eventually_nonsingular_toAffine_chartAtInfinity hl₀).mono fun _ hz ↦
    ⟨hz.1, L.mk_eq_weierstrassPoint_toProjective hz.1 hz.2⟩

/-- The Weierstrass point map, including its extension at lattice points, is continuous in the
analytic topology on the native projective curve. -/
theorem continuous_weierstrassPoint_toProjective (L : PeriodPair) :
    Continuous (fun z ↦ (L.weierstrassPoint z).toProjective) := by
  refine continuous_iff_continuousAt.mpr fun z₀ ↦ ?_
  obtain ⟨P, hP, h⟩ := L.exists_analyticAt_mk_eq_weierstrassPoint_toProjective z₀
  exact Projective.Point.continuousAt_of_eventually_eq_mk hP.continuousAt h

open Classical in
/-- *Complex uniformization as topological groups*: the Weierstrass point map induces an isomorphism
of topological groups $`\mathbb{C} / \Lambda \simeq_{t+} E_\Lambda(\mathbb{C})` onto the projective
points of the Weierstrass curve of $`\Lambda`, with their analytic topology. -/
noncomputable def weierstrassPointContinuousAddEquiv (L : PeriodPair) :
    ℂ ⧸ L.lattice.toAddSubgroup ≃ₜ+ L.weierstrassCurve.toProjective.Point :=
  let e := L.weierstrassPointEquiv.trans
    (Projective.Point.toAffineAddEquiv L.weierstrassCurve.toProjective).symm
  -- A continuous bijection from the compact torus to the Hausdorff curve is a homeomorphism.
  have hc : Continuous e := (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr <| by
    convert L.continuous_weierstrassPoint_toProjective using 1
    ext z
    simp [e, weierstrassPointEquiv_mk]
  { e with
    continuous_toFun := hc
    continuous_invFun := hc.continuous_symm_of_equiv_compact_to_t2 (f := e.toEquiv) }

/-- The isomorphism $`\mathbb{C} / \Lambda \simeq_{t+} E_\Lambda(\mathbb{C})` sends the class of
{lean}`z` to the point $`(\mathcal{P}(z), \mathcal{P}'(z) / 2)`, and the class of a lattice point to
the point at infinity.
-/
@[simp]
theorem weierstrassPointContinuousAddEquiv_mk (L : PeriodPair) (z : ℂ) :
    L.weierstrassPointContinuousAddEquiv z = (L.weierstrassPoint z).toProjective := by
  rw [weierstrassPointContinuousAddEquiv, ContinuousAddEquiv.coe_mk, AddEquiv.trans_apply,
    weierstrassPointEquiv_mk, Projective.Point.toAffineAddEquiv_symm_apply]

/-- The inverse of $`\mathbb{C} / \Lambda \simeq_{t+} E_\Lambda(\mathbb{C})` sends the point
$`(\mathcal{P}(z), \mathcal{P}'(z) / 2)` to the class of {lean}`z`. -/
@[simp]
theorem weierstrassPointContinuousAddEquiv_symm_weierstrassPoint (L : PeriodPair) (z : ℂ) :
    L.weierstrassPointContinuousAddEquiv.symm (L.weierstrassPoint z).toProjective = z :=
  (ContinuousAddEquiv.symm_apply_eq _).mpr (L.weierstrassPointContinuousAddEquiv_mk z).symm

end PeriodPair

namespace WeierstrassCurve.Projective.Point

/-- *The points of a complex elliptic curve form a connected space* in their analytic
topology. -/
instance instConnectedSpace (W : Projective ℂ) [W.IsElliptic] : ConnectedSpace W.Point := by
  obtain ⟨τ, C, rfl⟩ := exists_variableChange_smul_weierstrassCurve_periodPair_eq W
  have : ConnectedSpace τ.periodPair.weierstrassCurve.toProjective.Point :=
    (τ.periodPair.weierstrassPointContinuousAddEquiv.surjective.comp
      QuotientAddGroup.mk_surjective).connectedSpace
      ((map_continuous _).comp QuotientAddGroup.continuous_mk)
  exact (continuousAddEquivVariableChange _ C).symm.surjective.connectedSpace (map_continuous _)

end WeierstrassCurve.Projective.Point
