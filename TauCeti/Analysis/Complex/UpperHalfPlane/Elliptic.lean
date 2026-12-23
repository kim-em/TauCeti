/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RootsOfUnity.Quotient
public import TauCeti.Analysis.Complex.UpperHalfPlane.ProperAction
public import TauCeti.Analysis.Complex.UpperHalfPlane.Stabilizer
public import TauCeti.Topology.Algebra.GroupAction.Quotient
public import TauCeti.Topology.MetricSpace.IsometricSMul
public import TauCeti.Topology.MetricSpace.Orbit.StabilizerBall.Basic
public import TauCeti.Topology.MetricSpace.ProperlyDiscontinuous
import scripts.DocRoles

set_option doc.verso true

/-!
# The elliptic disc of a point of the upper half-plane

Let $`\Gamma \le \operatorname{PSL}(2, \mathbb{R})` be a subgroup and $`z` a point of the upper
half-plane. The stabilizer of $`z` in $`\Gamma` acts by hyperbolic isometries fixing $`z`, so it
preserves every hyperbolic disc {name}`MulAction.stabilizerBall` of Γ, z and ε about $`z`. If the
action of $`\Gamma` is properly discontinuous — in particular if $`\Gamma` is discrete — then for
small $`\varepsilon` no other element of $`\Gamma` moves that disc to meet itself
({name}`TauCeti.exists_ball_disjoint_smul_of_notMem_stabilizer`). This separation result is the key
input identifying a neighbourhood in the full orbit space with the quotient of the disc by the
finite group {name}`MulAction.stabilizer` of Γ and z.

That orbit space is computed here. In the disc coordinate centred at $`z` the stabilizer acts by the
group of $`m`-th roots of unity, $`m` its order ({name}`Subgroup.stabilizerRotationEquiv`,
{name}`Subgroup.discCoordinate_smul_eq_rotation_smul`), and the disc of hyperbolic radius
$`\varepsilon` becomes the Euclidean disc of radius $`\operatorname{tanh}(\varepsilon / 2)`
({name}`UpperHalfPlane.image_discCoordinate_ball`). The orbit map of a rotation group of order $`m`
on a disc is $`u \mapsto u^m` ({name}`TauCeti.rootsOfUnityBallQuotientHomeomorph`), so the orbit
space is again a disc, with coordinate $`(\text{disc coordinate})^m`. This power-map model is
intended for the later construction of a smooth chart on the full quotient and the proof that its
quotient map has multiplicity $`m`; those conclusions are not established in this file.

## Main declarations

* {forward}`Subgroup.coe_smul_stabilizerBall_of_coe_eq`: an element of the stabilizer acts on
  {name}`MulAction.stabilizerBall` of Γ, z and ε as any of its lifts to
  $`\operatorname{SL}(2, \mathbb{R})`. The invariant disc is the generic
  {name}`MulAction.stabilizerBall` from
  {module}`TauCeti.Topology.MetricSpace.Orbit.StabilizerBall.Basic`.
* {forward}`Subgroup.stabilizerBallHomeomorph`: the disc coordinate, as a homeomorphism from that
  disc onto a Euclidean disc, equivariant for {name}`Subgroup.stabilizerRotationEquiv`.
* {forward}`Subgroup.stabilizerBallQuotientHomeomorph`: the orbit space of the invariant disc under
  the stabilizer is the Euclidean disc of radius $`\operatorname{tanh}(\varepsilon / 2)^m`, with
  coordinate the $`m`-th power of the disc coordinate.
* {forward}`Subgroup.eventually_isOpenEmbedding_orbitRelQuotientMap_stabilizerBall`: for all
  sufficiently small positive radii, the induced map {name}`SubMulAction.orbitRelQuotientMap` from
  the local orbit space to $`\Gamma \backslash \mathbb{H}` is an open embedding.

## References

* Hershel Farkas and Irwin Kra, _Riemann Surfaces_, Graduate Texts in Mathematics 71, Springer,
  second edition, 1992, Chapter I §§4–5.
* Svetlana Katok, _Fuchsian Groups_, Chicago Lectures in Mathematics, University of Chicago
  Press, 1992, §2.4.
* Rick Miranda, _Algebraic Curves and Riemann Surfaces_, Graduate Studies in Mathematics 5,
  American Mathematical Society, 1995, Chapter III §§3–4.
-/

public section

noncomputable section

open Filter Matrix.ProjectiveSpecialLinearGroup Metric MulAction Set Topology UpperHalfPlane

open scoped MatrixGroups Pointwise

namespace Subgroup

open TauCeti

variable (Γ : Subgroup PSL(2, ℝ)) (z : ℍ) (ε : ℝ)

variable {Γ z ε} in
/-- On the invariant disc, an element of the stabilizer of {lean}`z` acts as any of its lifts to
$`\operatorname{SL}(2, \mathbb{R})`. -/
theorem coe_smul_stabilizerBall_of_coe_eq (q : stabilizer Γ z) {g : SL(2, ℝ)}
    (hg : (g : PSL(2, ℝ)) = ((q : Γ) : PSL(2, ℝ))) (τ : stabilizerBall Γ z ε) :
    ((q • τ : stabilizerBall Γ z ε) : ℍ) = g • (τ : ℍ) := by
  rw [SubMulAction.val_smul, Subgroup.smul_def, Subgroup.smul_def, ← hg, pslMk_smul]

/-- *The disc coordinate flattens the invariant hyperbolic disc*: it is a homeomorphism from the
hyperbolic disc of radius {lean}`ε` about {lean}`z` onto the Euclidean disc of radius
$`\operatorname{tanh}(\varepsilon / 2)` about $`0`, carrying the stabilizer action to the rotation
action of the $`m`-th roots of unity by {forward}`Subgroup.stabilizerBallHomeomorph_smul`. Its
underlying coordinate and explicit inverse are holomorphic by
{name}`UpperHalfPlane.mdifferentiable_discCoordinate` and
{name}`UpperHalfPlane.analyticOnNhd_discCoordinateHomeomorph_symm`.

The stabilizer is assumed finite because the codomain needs it: {name}`TauCeti.rootsOfUnityBall`
with parameter $`m` is defined only for $`m \ne 0`, and for $`m = 0` the group
{lean}`rootsOfUnity 0 ℂ` is the whole unit group, which does not preserve a disc. The
finiteness-free geometry is {name}`UpperHalfPlane.discCoordinateHomeomorph` together with
{name}`UpperHalfPlane.image_discCoordinate_ball`, of which this is the packaging against the
roots-of-unity model. -/
def stabilizerBallHomeomorph [Finite (stabilizer Γ z)] :
    stabilizerBall Γ z ε ≃ₜ
      rootsOfUnityBall (Nat.card (stabilizer Γ z)) (Real.tanh (ε / 2)) where
  toFun τ :=
    ⟨discCoordinate z τ, mem_rootsOfUnityBall.mpr (mem_ball_iff_norm_discCoordinate_lt.mp
        (by simpa only [mem_stabilizerBall, mem_ball] using τ.property))⟩
  invFun u :=
    ⟨(discCoordinateHomeomorph z).symm
        (.mk u ((mem_rootsOfUnityBall.mp u.property).trans (Real.tanh_lt_one _))),
      by
        rw [mem_stabilizerBall, ← mem_ball, mem_ball_iff_norm_discCoordinate_lt,
          discCoordinate_discCoordinateHomeomorph_symm, Complex.UnitDisc.coe_mk]
        exact mem_rootsOfUnityBall.mp u.property⟩
  left_inv τ :=
    Subtype.ext <| discCoordinate_injective z <| by
      simp only [discCoordinate_discCoordinateHomeomorph_symm, Complex.UnitDisc.coe_mk]
  right_inv u :=
    Subtype.ext <| by
      simp only [discCoordinate_discCoordinateHomeomorph_symm, Complex.UnitDisc.coe_mk]
  continuous_toFun :=
    Continuous.subtype_mk ((continuous_discCoordinate z).comp continuous_subtypeVal) _
  continuous_invFun := by
    refine Continuous.subtype_mk
      ((discCoordinateHomeomorph z).symm.continuous.comp ?_) _
    exact Complex.UnitDisc.isEmbedding_coe.continuous_iff.mpr continuous_subtypeVal

@[simp]
theorem coe_stabilizerBallHomeomorph [Finite (stabilizer Γ z)] (τ : stabilizerBall Γ z ε) :
    (stabilizerBallHomeomorph Γ z ε τ : ℂ) = discCoordinate z τ :=
  (rfl)

/-- *The disc coordinate conjugates the stabilizer action to a rotation action*: it is equivariant
along the identification {name}`Subgroup.stabilizerRotationEquiv` of the stabilizer of {lean}`z`
with the $`m`-th roots of unity. -/
-- Transport the action before simplifying the dependent invariant-ball subtype.
@[simp↓]
theorem stabilizerBallHomeomorph_smul [Finite (stabilizer Γ z)] (q : stabilizer Γ z)
    (τ : stabilizerBall Γ z ε) :
    stabilizerBallHomeomorph Γ z ε (q • τ) =
      Subgroup.stabilizerRotationEquiv Γ z q • stabilizerBallHomeomorph Γ z ε τ :=
  Subtype.ext <| by
    rw [coe_stabilizerBallHomeomorph, SubMulAction.val_smul, SubMulAction.val_smul,
      Subgroup.coe_stabilizerRotationEquiv, coe_stabilizerBallHomeomorph,
      Subgroup.discCoordinate_smul_eq_rotation_smul]

/-- On the invariant disc, two points lie in the same stabilizer orbit exactly when their disc
coordinates lie in the same orbit of the $`m`-th roots of unity. -/
theorem orbitRel_stabilizerBall_iff [Finite (stabilizer Γ z)] (τ σ : stabilizerBall Γ z ε) :
    orbitRel (stabilizer Γ z) (stabilizerBall Γ z ε) τ σ ↔
      orbitRel (rootsOfUnity (Nat.card (stabilizer Γ z)) ℂ)
        (rootsOfUnityBall (Nat.card (stabilizer Γ z)) (Real.tanh (ε / 2)))
        (stabilizerBallHomeomorph Γ z ε τ) (stabilizerBallHomeomorph Γ z ε σ) := by
  simp only [orbitRel_apply, mem_orbit_iff]
  refine ⟨fun ⟨q, hq⟩ ↦ ⟨Subgroup.stabilizerRotationEquiv Γ z q, ?_⟩, fun ⟨ζ, hζ⟩ ↦ ?_⟩
  · rw [← stabilizerBallHomeomorph_smul, hq]
  · obtain ⟨q, rfl⟩ := (Subgroup.stabilizerRotationEquiv Γ z).surjective ζ
    exact ⟨q, (stabilizerBallHomeomorph Γ z ε).injective
      (by rw [stabilizerBallHomeomorph_smul, hζ])⟩

/-- *The stabilizer quotient coordinate.* For $`0 \le \varepsilon`, the orbit space of the invariant
hyperbolic disc of radius {lean}`ε` about {lean}`z` under the stabilizer of {lean}`z`, a group of
order $`m`, is the Euclidean disc of radius $`\operatorname{tanh}(\varepsilon / 2)^m`; the
identification sends the orbit of $`\tau` to the $`m`-th power of its disc coordinate. A positive
radius and a later quotient-neighbourhood construction are needed to turn this model into a chart on
the full {lean}`Γ`-orbit space. The separation supplied by
{name}`TauCeti.exists_ball_disjoint_smul_of_notMem_stabilizer` is one input to that later
construction. -/
def stabilizerBallQuotientHomeomorph [Finite (stabilizer Γ z)] (hε : 0 ≤ ε) :
    orbitRel.Quotient (stabilizer Γ z) (stabilizerBall Γ z ε) ≃ₜ
      ball (0 : ℂ) (Real.tanh (ε / 2) ^ Nat.card (stabilizer Γ z)) :=
  (Homeomorph.Quotient.congr (stabilizerBallHomeomorph Γ z ε)
      (orbitRel_stabilizerBall_iff Γ z ε)).trans
    (rootsOfUnityBallQuotientHomeomorph (r := Real.tanh (ε / 2)) (by
      rw [← Real.tanh_zero]
      exact Real.tanh_strictMono.monotone (by linarith)))

@[simp]
theorem coe_stabilizerBallQuotientHomeomorph_mk [Finite (stabilizer Γ z)] (hε : 0 ≤ ε)
    (τ : stabilizerBall Γ z ε) :
    (stabilizerBallQuotientHomeomorph Γ z ε hε (Quotient.mk _ τ) : ℂ) =
      discCoordinate z τ ^ Nat.card (stabilizer Γ z) := by
  rw [stabilizerBallQuotientHomeomorph, Homeomorph.trans_apply,
    Homeomorph.Quotient.congr_mk,
    coe_rootsOfUnityBallQuotientHomeomorph_mk, coe_stabilizerBallHomeomorph]

variable [ProperlyDiscontinuousSMul Γ ℍ]

/-- *The local orbit space of a small disc is open in $`\Gamma \backslash \mathbb{H}`.* If {lean}`Γ`
acts properly discontinuously, then for every small enough $`\varepsilon > 0` the map from the orbit
space of the hyperbolic disc of radius $`\varepsilon` about {lean}`z` under the stabilizer of
{lean}`z` to the orbit space of {lean}`Γ` is an open embedding. -/
theorem eventually_isOpenEmbedding_orbitRelQuotientMap_stabilizerBall :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsOpenEmbedding (stabilizerBall Γ z ε).orbitRelQuotientMap := by
  filter_upwards [TauCeti.eventually_smul_eq_self_of_image_smul_ball_inter_nonempty Γ z] with ε hε
  refine (stabilizerBall Γ z ε).isOpenEmbedding_orbitRelQuotientMap
    (by simpa only [coe_stabilizerBall] using isOpen_ball (x := z) (ε := ε)) ?_
  intro g y hy hgy
  rw [mem_stabilizerBall, ← mem_ball] at hy hgy
  exact mem_stabilizer_iff.mpr (hε g ⟨g • y, ⟨y, hy, rfl⟩, hgy⟩)

end Subgroup
