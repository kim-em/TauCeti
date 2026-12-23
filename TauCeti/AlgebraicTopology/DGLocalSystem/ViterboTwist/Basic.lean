/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.Orientation.Viterbo
public import TauCeti.AlgebraicTopology.DGLocalSystem.TorusSign
import scripts.DocRoles

set_option doc.verso true

/-!
# The degree-zero Viterbo twist on the free loop space

Let $`M` be a topological manifold of dimension $`d`, $`R` a commutative ring and
$`c : H_2(M; \mathbb{Z}) \to \mathbb{Z}/2` an additive map. The Viterbo isomorphism with DG
coefficients for the cotangent bundle of $`M` identifies symplectic homology with the homology of
the free loop space $`\mathcal{L}M` twisted by the degree-zero rank-one local system

$`\eta_0 = \sigma \otimes \operatorname{ev}_0^*(o_M^{-1}) \otimes \operatorname{ev}_0^*(o_M^{-w})`

of Barraud–Damian–Humilière–Oancea (§§1.5 and 4.1), where $`\sigma` is the sign system along which a
loop of free loops acts by $`(-1)^{\langle w_2(TM), a\rangle}` for the class $`a` of the torus it
sweeps out, $`o_M` is the orientation local system and $`w(\gamma)` is $`0` on loops preserving the
local orientations and $`-1` on the others. This file defines the twist for an arbitrary $`c` in
place of the pairing with the second Stiefel–Whitney class
({forward}`TauCeti.RankOneLocalSystem.viterboTwist`), as the product of the torus sign of $`c`
({name}`TauCeti.RankOneLocalSystem.torusSign`) with the orientation part
({name}`TauCeti.RankOneLocalSystem.viterboOrientationTwist`); for $`c = \langle w_2(TM), -\rangle`
it is $`\eta_0`.

The laws of the two factors combine:

* on the component of a loop $`\gamma` preserving the orientation the twist is
  $`\sigma_c \otimes \operatorname{ev}_0^* o_M`
  ({forward}`TauCeti.RankOneLocalSystem.viterboTwist_eq_torusSign_mul_pullback_of_orientationSign_eq_one`),
  and a loop $`\Lambda` of free loops acts on it by $`(-1)^c(a)`, for the torus class $`a` of
  $`\Lambda`, times the orientation character of the loop traced by the base points
  ({forward}`TauCeti.RankOneLocalSystem.viterboTwist_ρ_apply_of_orientationSign_eq_one`);
* on the component of a loop reversing the orientation the twist is the torus sign $`\sigma_c`
  ({forward}`TauCeti.RankOneLocalSystem.viterboTwist_eq_torusSign_of_orientationSign_ne_one`), on
  which $`\Lambda` acts by $`(-1)^c(a)` alone
  ({forward}`TauCeti.RankOneLocalSystem.viterboTwist_ρ_apply_of_orientationSign_ne_one`);
* along the constant loops the twist is the orientation local system of $`M`, $`i_M^* \eta_0 = o_M`
  ({forward}`TauCeti.RankOneLocalSystem.pullback_constMap_viterboTwist`), since the torus sign is
  trivial there;
* it is trivial along the rotation of every loop
  ({forward}`TauCeti.RankOneLocalSystem.viterboTwist_ρ_rotationLoop`). Rotating a loop $`\gamma`
  once around itself sweeps out the torus $`(s, t) \mapsto \gamma(s + t)`, which factors through the
  circle, so $`c` vanishes on its class; and the factor $`\operatorname{ev}_0^*(o_M^{-w})` cancels
  the orientation sign of $`\gamma` by which $`\operatorname{ev}_0^* o_M` alone acts along it. This
  is the source's check on $`\mathbb{R}P^2`: on the component of an orientation-reversing loop
  $`\eta_0 = \sigma`, and it has monodromy $`+1` along the rotation;
* it is its own inverse ({forward}`TauCeti.RankOneLocalSystem.inv_viterboTwist`), and it is trivial
  over a ring in which $`2 = 0`
  ({forward}`TauCeti.RankOneLocalSystem.viterboTwist_eq_one_of_two_eq_zero`);
* it is defined over $`\mathbb{Z}`: extending its coefficients along a ring homomorphism from $`R`
  to $`R'` gives the twist with coefficients in $`R'`
  ({forward}`TauCeti.RankOneLocalSystem.mapRingHom_viterboTwist`), since both factors act by signs
  $`\pm1` ({name}`TauCeti.RankOneLocalSystem.mapRingHom_torusSign`,
  {name}`TauCeti.RankOneLocalSystem.mapRingHom_viterboOrientationTwist`). So the twist over any
  commutative ring is the extension of coefficients of the twist over $`\mathbb{Z}`;
* it is additive in the class through the torus sign,
  $`\eta_0(c + c') = \eta_0(c) \otimes \sigma_{c'}`
  ({forward}`TauCeti.RankOneLocalSystem.viterboTwist_add`);
* on an orientable manifold it is the torus sign
  ({forward}`TauCeti.HomologicalOrientation.viterboTwist_eq_torusSign`), so it is trivial exactly
  when $`c` vanishes on the torus classes or $`2 = 0`
  ({forward}`TauCeti.HomologicalOrientation.viterboTwist_eq_one_iff`); for $`c = 0`, the case of an
  orientable spin manifold, it is trivial;
* it is natural under free loop maps: along the free loop map of $`f : P \to M` it pulls back to the
  torus sign of $`c \circ f_*` times the twist of the orientation characters of $`M` pulled back
  along $`f` ({forward}`TauCeti.RankOneLocalSystem.pullback_map_viterboTwist`).

The Viterbo isomorphism with DG coefficients pairs a DG local system $`\mathcal{F}` on
$`\mathcal{L}M` with the local system $`(\mathcal{L}\pi)^*(\mathcal{F} \otimes \eta_0)` on the free
loops of the cotangent bundle, pulled back along the free loop map of the projection $`\pi`
(Corollary 4.17 of Barraud–Damian–Humilière–Oancea). Along the constant loops of the total space,
and for any map $`f : P \to M` in place of $`\pi`, this transfer is
$`f^*(i_M^* \mathcal{F} \otimes o_M)`, naturally in $`\mathcal{F}`
({forward}`TauCeti.RankOneLocalSystem.viterboTwistTensorPullbackMapConstMapIso`), since
$`i_P^* (\mathcal{L}f)^* \eta_0` is $`f^* o_M`
({forward}`TauCeti.RankOneLocalSystem.pullback_constMap_pullback_map_viterboTwist`). This is the
twisted local system $`i_M^* \mathcal{F} \otimes o_M` of the zero-energy part of the Viterbo
isomorphism, read on the cotangent bundle.

The torus sign, and so the twist, is defined for manifolds $`M` in the lowest universe.

## Main definitions

* {forward}`TauCeti.RankOneLocalSystem.viterboTwist` applied to R, hd, c and γ: the degree-zero
  Viterbo twist
  $`\sigma_c \otimes \operatorname{ev}_0^*(o_M^{-1}) \otimes \operatorname{ev}_0^*(o_M^{-w})` on the
  free loop space based at $`\gamma`.

## Main results

* {forward}`TauCeti.RankOneLocalSystem.viterboTwist_eq_torusSign_mul_pullback_of_orientationSign_eq_one`,
  {forward}`TauCeti.RankOneLocalSystem.viterboTwist_eq_torusSign_of_orientationSign_ne_one`: the
  twist is $`\sigma_c \otimes \operatorname{ev}_0^* o_M` on the component of a loop preserving the
  orientation and $`\sigma_c` on the component of a loop reversing it.
* {forward}`TauCeti.RankOneLocalSystem.viterboTwist_ρ_apply_of_orientationSign_eq_one`,
  {forward}`TauCeti.RankOneLocalSystem.viterboTwist_ρ_apply_of_orientationSign_ne_one`: its
  monodromy on each kind of component.
* {forward}`TauCeti.RankOneLocalSystem.pullback_constMap_viterboTwist`: $`i_M^* \eta_0 = o_M`.
* {forward}`TauCeti.RankOneLocalSystem.viterboTwist_ρ_rotationLoop`: the twist is trivial along the
  rotation of every loop.
* {forward}`TauCeti.RankOneLocalSystem.inv_viterboTwist`: the twist is its own inverse.
* {forward}`TauCeti.RankOneLocalSystem.mapRingHom_viterboTwist`: the twist is compatible with
  extension of coefficients.
* {forward}`TauCeti.RankOneLocalSystem.viterboTwist_add`:
  $`\eta_0(c + c') = \eta_0(c) \otimes \sigma_{c'}`.
* {forward}`TauCeti.RankOneLocalSystem.pullback_map_viterboTwist`: the twist is natural under free
  loop maps.
* {forward}`TauCeti.RankOneLocalSystem.pullback_constMap_pullback_map_viterboTwist`,
  {forward}`TauCeti.RankOneLocalSystem.viterboTwistTensorPullbackMapConstMapIso`: along the constant
  loops, $`i_P^* (\mathcal{L}f)^* \eta_0 = f^* o_M` and
  $`i_P^* (\mathcal{L}f)^*(\mathcal{F} \otimes \eta_0) \cong f^*(i_M^* \mathcal{F} \otimes o_M)`.
* {forward}`TauCeti.HomologicalOrientation.viterboTwist_eq_one_iff`: on an orientable manifold the
  twist is trivial exactly when $`c` vanishes on the torus classes or $`2 = 0`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §§1.5 and 4.1, and Corollary 4.17.
* M. Abouzaid, _Symplectic cohomology and Viterbo's theorem_, in *Free loop spaces in geometry and
  topology*, IRMA Lect. Math. Theor. Phys. 24, EMS (2015), §§5–6.
-/

public section

noncomputable section

open Module

namespace TauCeti

open MooreFreeLoopSpace

variable {M E : Type} [TopologicalSpace M] [T2Space M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M] {d : ℕ}
  (R : Type*) [CommRing R] (hd : finrank ℝ E = d)
  (c : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
    (ModuleCat.of ℤ ℤ)).obj (TopCat.of M) →+ ZMod 2)

namespace RankOneLocalSystem

/-- The *degree-zero Viterbo twist*
$`\sigma_c \otimes \operatorname{ev}_0^*(o_M^{-1}) \otimes \operatorname{ev}_0^*(o_M^{-w})` on the
free loop space of a manifold {lean}`M`, based at a free loop {lean}`γ`: the product of the torus
sign of an additive map $`c : H_2(M; \mathbb{Z}) \to \mathbb{Z}/2` with the orientation part of the
twist. For {lean}`c` the pairing with the second Stiefel–Whitney class of {lean}`M` it is the twist
$`\eta_0` of the Viterbo isomorphism with DG coefficients for the cotangent bundle of {lean}`M`. -/
def viterboTwist (γ : MooreFreeLoopSpace M) : RankOneLocalSystem (MooreFreeLoopSpace M) γ R :=
  torusSign R c γ * viterboOrientationTwist R hd γ

variable {R}

theorem viterboTwist_def (γ : MooreFreeLoopSpace M) :
    viterboTwist R hd c γ = torusSign R c γ * viterboOrientationTwist R hd γ :=
  (rfl)

/-- A loop of free loops acts on the Viterbo twist by the product of its actions on the torus sign
and on the orientation part. -/
theorem viterboTwist_ρ_apply (γ : MooreFreeLoopSpace M)
    (Λ : MooreLoopSpace (MooreFreeLoopSpace M) γ) :
    (viterboTwist R hd c γ).ρ Λ = (torusSign R c γ).ρ Λ * (viterboOrientationTwist R hd γ).ρ Λ := by
  rw [viterboTwist_def, mul_ρ, MonoidHom.mul_apply]

/-! ### The two kinds of components -/

/-- *On the component of a loop preserving the orientation, the Viterbo twist is
$`\sigma_c \otimes \operatorname{ev}_0^* o_M`.* -/
theorem viterboTwist_eq_torusSign_mul_pullback_of_orientationSign_eq_one
    {γ : MooreFreeLoopSpace M} (h : orientationSign hd γ = 1) :
    viterboTwist R hd c γ =
      torusSign R c γ *
        pullback (basepointMap M) (basepointMap_apply γ) (orientation R hd γ.basepoint) := by
  rw [viterboTwist_def, viterboOrientationTwist_eq_pullback_of_orientationSign_eq_one hd h]

/-- *On the component of a loop reversing the orientation, the Viterbo twist is the torus sign*
$`\sigma_c`: there the two orientation factors cancel. -/
theorem viterboTwist_eq_torusSign_of_orientationSign_ne_one {γ : MooreFreeLoopSpace M}
    (h : orientationSign hd γ ≠ 1) : viterboTwist R hd c γ = torusSign R c γ := by
  rw [viterboTwist_def, viterboOrientationTwist_eq_one_of_orientationSign_ne_one hd h, mul_one]

/-- *The action on the Viterbo twist on the component of a loop preserving the orientation*: a loop
{lean}`Λ` of free loops acts by $`(-1)^c(a)`, for the torus class $`a` of {lean}`Λ`, times the
orientation character of the loop $`ev_0 \circ \Lambda` traced by the base points. -/
theorem viterboTwist_ρ_apply_of_orientationSign_eq_one {γ : MooreFreeLoopSpace M}
    (h : orientationSign hd γ = 1) (Λ : MooreLoopSpace (MooreFreeLoopSpace M) γ) :
    (viterboTwist R hd c γ).ρ Λ =
      Units.map (Int.castRingHom R).toMonoidHom
        ((-1 : ℤˣ) ^ c (γ.torusClassHom (Additive.ofMul (MooreLoopSpace.fundamentalGroupHom γ Λ))) *
          orientationCharacter hd γ.basepoint (MooreLoopSpace.fundamentalGroupHom γ.basepoint
            (MooreLoopSpace.map (basepointMap M) (basepointMap_apply γ) Λ))) := by
  rw [viterboTwist_ρ_apply, torusSign_ρ_apply, viterboOrientationTwist_ρ_apply, map_mul]
  simp only [h, ↓reduceIte]

/-- *The action on the Viterbo twist on the component of a loop reversing the orientation*: a
loop {lean}`Λ` of free loops acts by $`(-1)^c(a)` alone, for the torus class $`a` of {lean}`Λ`. -/
theorem viterboTwist_ρ_apply_of_orientationSign_ne_one {γ : MooreFreeLoopSpace M}
    (h : orientationSign hd γ ≠ 1) (Λ : MooreLoopSpace (MooreFreeLoopSpace M) γ) :
    (viterboTwist R hd c γ).ρ Λ =
      Units.map (Int.castRingHom R).toMonoidHom
        ((-1 : ℤˣ) ^
          c (γ.torusClassHom (Additive.ofMul (MooreLoopSpace.fundamentalGroupHom γ Λ)))) := by
  rw [viterboTwist_eq_torusSign_of_orientationSign_ne_one hd c h, torusSign_ρ_apply]

/-- For $`c = 0` the Viterbo twist is its orientation part. -/
@[simp]
theorem viterboTwist_zero (γ : MooreFreeLoopSpace M) :
    viterboTwist R hd 0 γ = viterboOrientationTwist R hd γ := by
  rw [viterboTwist_def, torusSign_zero, one_mul]

/-- *The Viterbo twist is trivial along the rotation of every loop.* Rotating a loop once around
itself sweeps out a torus that factors through the circle, so the torus sign is trivial along it
({name}`TauCeti.RankOneLocalSystem.torusSign_ρ_rotationLoop`), and so is the orientation part
({name}`TauCeti.RankOneLocalSystem.viterboOrientationTwist_ρ_rotationLoop`). -/
@[simp]
theorem viterboTwist_ρ_rotationLoop (γ : MooreFreeLoopSpace M) :
    (viterboTwist R hd c γ).ρ γ.rotationLoop = 1 := by
  rw [viterboTwist_ρ_apply, torusSign_ρ_rotationLoop, viterboOrientationTwist_ρ_rotationLoop,
    mul_one]

/-- *The Viterbo twist is its own inverse.* -/
@[simp]
theorem inv_viterboTwist (γ : MooreFreeLoopSpace M) :
    (viterboTwist R hd c γ)⁻¹ = viterboTwist R hd c γ := by
  rw [viterboTwist_def, mul_inv, inv_torusSign, viterboOrientationTwist_eq_freeLoopTwist,
    inv_freeLoopTwist]

/-- *Over a ring of characteristic two the Viterbo twist is trivial.* -/
theorem viterboTwist_eq_one_of_two_eq_zero (h2 : (2 : R) = 0) (γ : MooreFreeLoopSpace M) :
    viterboTwist R hd c γ = 1 := by
  rw [viterboTwist_def, torusSign_eq_one_of_two_eq_zero c h2,
    viterboOrientationTwist_eq_freeLoopTwist, freeLoopTwist_eq_one_of_two_eq_zero h2, one_mul]

/-- *The Viterbo twist is defined over $`\mathbb{Z}`*: extending its coefficients along a ring
homomorphism {lean}`φ : R →+* R'` gives the Viterbo twist with coefficients in {lean}`R'`. Taking
for {lean}`φ` the map {lean}`ℤ →+* R`, the twist over any commutative ring is the extension of
coefficients of the twist over $`\mathbb{Z}`. -/
@[simp]
theorem mapRingHom_viterboTwist {R' : Type*} [CommRing R'] (φ : R →+* R')
    (γ : MooreFreeLoopSpace M) : mapRingHom φ (viterboTwist R hd c γ) = viterboTwist R' hd c γ := by
  rw [viterboTwist_def, viterboTwist_def, map_mul, mapRingHom_torusSign,
    mapRingHom_viterboOrientationTwist]

/-- *The tensor law of the Viterbo twist in the class*: replacing {lean}`c` by $`c + c'` tensors the
twist with the torus sign of {lean}`c'`, $`\eta_0(c + c') = \eta_0(c) \otimes \sigma_{c'}`. -/
theorem viterboTwist_add
    (c' : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of M) →+ ZMod 2) (γ : MooreFreeLoopSpace M) :
    viterboTwist R hd (c + c') γ = viterboTwist R hd c γ * torusSign R c' γ := by
  rw [viterboTwist_def, viterboTwist_def, torusSign_add, mul_right_comm]

/-- *Along the constant loops the Viterbo twist is the orientation local system*:
$`i_M^* \eta_0 = o_M`, since the torus sign is trivial along the constant loops. -/
@[simp]
theorem pullback_constMap_viterboTwist (x : M) :
    pullback (constMap M) (constMap_apply x) (viterboTwist R hd c (const x)) =
      orientation R hd x := by
  rw [viterboTwist_def, map_mul, pullback_constMap_torusSign,
    pullback_constMap_viterboOrientationTwist, one_mul]

/-! ### Free loop maps and the transfer of local systems -/

/-- *The Viterbo twist is natural under free loop maps*: its pullback along the free loop map of
$`f : P \to M` is the torus sign of $`c \circ f_*`, where $`f_*` is the push-forward on
$`H_2(-; \mathbb{Z})`, times the twist of the orientation characters of {lean}`M` pulled back along
{lean}`f`. -/
theorem pullback_map_viterboTwist {P : Type} [TopologicalSpace P] (f : C(P, M))
    {γ : MooreFreeLoopSpace P} {δ : MooreFreeLoopSpace M} (hf : map f γ = δ) :
    pullback (map f) hf (viterboTwist R hd c δ) =
      torusSign R (c.comp (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
          (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom f)).hom.toAddMonoidHom) γ *
        freeLoopTwist R (fun p ↦ (orientationCharacter hd (f p)).comp (FundamentalGroup.map f p))
          γ := by
  rw [viterboTwist_def, map_mul, pullback_map_torusSign, pullback_map_viterboOrientationTwist]

/-- *Along the constant loops, the Viterbo twist pulled back along a free loop map is the
pulled-back orientation local system*: $`i_P^* (\mathcal{L}f)^* \eta_0 = f^* o_M` for
$`f : P \to M`, where $`i_P : P \to \mathcal{L}P` is the inclusion of the constant loops. For the
projection of the cotangent bundle of {lean}`M`, this is the twist that the transferred local
systems carry on the constant loops. -/
theorem pullback_constMap_pullback_map_viterboTwist {P : Type*} [TopologicalSpace P]
    (f : C(P, M)) (x : P) :
    pullback (constMap P) (constMap_apply x)
        (pullback (map f) (map_const f x) (viterboTwist R hd c (const (f x)))) =
      pullback f rfl (orientation R hd (f x)) := by
  rw [pullback_constMap_pullback_map, pullback_constMap_viterboTwist]

open CategoryTheory

universe uM

/-- *The transfer $`(\mathcal{L}f)^*(\mathcal{F} \otimes \eta_0)` along the constant loops*: for a
map $`f : P \to M` and a DG local system $`\mathcal{F}` on $`\mathcal{L}M`, the DG local system
$`\mathcal{F} \otimes \eta_0` pulled back along the free loop map of {lean}`f` and then along the
constant loops of {lean}`P` is $`i_M^* \mathcal{F} \otimes o_M` pulled back along {lean}`f`,
naturally in $`\mathcal{F}`. For the projection $`\pi` of the cotangent bundle of {lean}`M`,
$`(\mathcal{L}\pi)^*(\mathcal{F} \otimes \eta_0)` is the local system on the free loops of the
cotangent bundle that the Viterbo isomorphism with DG coefficients pairs with $`\mathcal{F}`, and
$`i_M^* \mathcal{F} \otimes o_M` is the twisted local system of its zero-energy part. -/
def viterboTwistTensorPullbackMapConstMapIso {P : Type*} [TopologicalSpace P] (f : C(P, M))
    (x : P) :
    (viterboTwist R hd c (const (f x))).tensor.{uM} ⋙
        DGLocalSystem.pullback R (map f) (map_const f x) ⋙
          DGLocalSystem.pullback R (constMap P) (constMap_apply x) ≅
      DGLocalSystem.pullback R (constMap M) (constMap_apply (f x)) ⋙
        (orientation R hd (f x)).tensor ⋙ DGLocalSystem.pullback R f rfl :=
  tensorPullbackMapConstMapIso f x _ ≪≫ eqToIso (by rw [pullback_constMap_viterboTwist])

/-- The component of {name}`viterboTwistTensorPullbackMapConstMapIso` at {lean}`𝓕`. -/
@[simp]
theorem viterboTwistTensorPullbackMapConstMapIso_hom_app {P : Type*} [TopologicalSpace P]
    (f : C(P, M)) (x : P) (𝓕 : DGLocalSystem.{uM} (MooreFreeLoopSpace M) (const (f x)) R) :
    (viterboTwistTensorPullbackMapConstMapIso hd c f x).hom.app 𝓕 =
      (tensorPullbackMapConstMapIso f x _).hom.app 𝓕 ≫
        eqToHom (by rw [pullback_constMap_viterboTwist]) := by
  rw [viterboTwistTensorPullbackMapConstMapIso, Iso.trans_hom, NatTrans.comp_app, eqToIso.hom,
    eqToHom_app]

/-- The component of the inverse of {name}`viterboTwistTensorPullbackMapConstMapIso` at {lean}`𝓕`.
-/
@[simp]
theorem viterboTwistTensorPullbackMapConstMapIso_inv_app {P : Type*} [TopologicalSpace P]
    (f : C(P, M)) (x : P) (𝓕 : DGLocalSystem.{uM} (MooreFreeLoopSpace M) (const (f x)) R) :
    (viterboTwistTensorPullbackMapConstMapIso hd c f x).inv.app 𝓕 =
      eqToHom (by rw [pullback_constMap_viterboTwist]) ≫
        (tensorPullbackMapConstMapIso f x _).inv.app 𝓕 := by
  rw [viterboTwistTensorPullbackMapConstMapIso, Iso.trans_inv, NatTrans.comp_app, eqToIso.inv,
    eqToHom_app]

end RankOneLocalSystem

namespace HomologicalOrientation

open RankOneLocalSystem

variable {R}

/-- *On an orientable manifold the Viterbo twist is the torus sign.* -/
theorem viterboTwist_eq_torusSign (o : HomologicalOrientation M E d) (γ : MooreFreeLoopSpace M) :
    viterboTwist R hd c γ = torusSign R c γ := by
  rw [viterboTwist_def, o.viterboOrientationTwist_eq_one R hd γ, mul_one]

/-- *On an orientable manifold the Viterbo twist is trivial exactly when {lean}`c` vanishes on the
torus classes at {lean}`γ`, or $`2 = 0` in {lean}`R`.* In particular it is trivial for $`c = 0`, the
case of an orientable spin manifold. -/
theorem viterboTwist_eq_one_iff (o : HomologicalOrientation M E d) (γ : MooreFreeLoopSpace M) :
    viterboTwist R hd c γ = 1 ↔
      (∀ g, c (γ.torusClassHom (Additive.ofMul g)) = 0) ∨ (2 : R) = 0 := by
  rw [o.viterboTwist_eq_torusSign, torusSign_eq_one_iff]

end HomologicalOrientation

end TauCeti
