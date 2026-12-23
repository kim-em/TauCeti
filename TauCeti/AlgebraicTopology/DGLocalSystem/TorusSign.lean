/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.RankOne
public import TauCeti.AlgebraicTopology.Homotopy.LoopSpace.TorusClass
public import TauCeti.Data.ZMod.IntUnitsPower
import scripts.DocRoles

set_option doc.verso true

/-!
# The torus sign local system on the free loop space

Let $`Q` be a space and $`c : H_2(Q; \mathbb{Z}) \to \mathbb{Z}/2` an additive map, for instance the
pairing with a mod-2 cohomology class such as the second Stiefel–Whitney class $`w_2` of a manifold.
A loop $`\Lambda` of free loops of $`Q` sweeps out a torus $`(s, t) \mapsto \Lambda t s` in $`Q`,
whose class in $`H_2(Q; \mathbb{Z})` is the torus class of $`\Lambda`
({name}`TauCeti.MooreFreeLoopSpace.torusClassHom`). The *torus sign* of $`c` at a free Moore loop
$`\gamma` is the rank-one local system on $`(\mathcal{L}Q, \gamma)` along which a loop $`\Lambda` of
free loops acts by the sign

$`(-1)^{c(\text{torus class of } \Lambda)}`

({forward}`TauCeti.RankOneLocalSystem.torusSign`,
{forward}`TauCeti.RankOneLocalSystem.torusSign_ρ_apply`), with coefficients in any commutative ring
$`R`. For $`c = \langle w_2(TQ), - \rangle` this is the sign system $`\sigma` of the degree-zero
twist
$`\eta_0 = \sigma \otimes \operatorname{ev}_0^*(o_Q^{-1}) \otimes \operatorname{ev}_0^*(o_Q^{-w})`
of Barraud–Damian–Humilière–Oancea (§§1.5 and 4.1), which enters their Viterbo isomorphism with DG
coefficients for $`T^*Q`; the other two factors are
{name (scope := "TauCeti.AlgebraicTopology.DGLocalSystem.Orientation.Viterbo")}`TauCeti.RankOneLocalSystem.viterboOrientationTwist`.
The sign only depends on $`c` through its values on torus classes.

The torus sign is additive in $`c`: $`\sigma_{c + c'} = \sigma_c \otimes \sigma_{c'}` and
$`\sigma_0 = 1` ({forward}`TauCeti.RankOneLocalSystem.torusSign_add`,
{forward}`TauCeti.RankOneLocalSystem.torusSign_zero`), and it is its own inverse. It is trivial
exactly when $`c` vanishes on the torus classes at $`\gamma` or $`2 = 0` in $`R`
({forward}`TauCeti.RankOneLocalSystem.torusSign_eq_one_iff`). At a constant loop the torus classes
are the Hurewicz classes of $`\pi_2(Q, x)`, so there the torus sign is trivial exactly when $`c`
vanishes on spherical classes or $`2 = 0`
({forward}`TauCeti.RankOneLocalSystem.torusSign_const_eq_one_iff`).

A loop of constant loops sweeps out a degenerate torus, so the torus sign is trivial along the
constant loops: its pullback along the inclusion $`Q \to \mathcal{L}Q` of the constant loops is
trivial ({forward}`TauCeti.RankOneLocalSystem.pullback_constMap_torusSign`). For
$`c = \langle w_2(TQ), - \rangle`, together with
{name (scope := "TauCeti.AlgebraicTopology.DGLocalSystem.Orientation.Viterbo")}`TauCeti.RankOneLocalSystem.pullback_constMap_viterboOrientationTwist`,
this identifies the pullback $`i_Q^* \eta_0` of the Viterbo twist along the constant loops with
$`o_Q`. Rotating a loop once around itself sweeps out a torus that factors through the circle, so
the torus sign is also trivial along the rotation of every loop
({forward}`TauCeti.RankOneLocalSystem.torusSign_ρ_rotationLoop`).

The torus sign is natural under the free loop map $`\mathcal{L}f : \mathcal{L}P \to \mathcal{L}Q` of
a map $`f : P \to Q` ({name}`TauCeti.MooreFreeLoopSpace.map`): its pullback along $`\mathcal{L}f` is
the torus sign of $`c \circ f_*`, with $`f_*` the push-forward on $`H_2(-; \mathbb{Z})`
({forward}`TauCeti.RankOneLocalSystem.pullback_map_torusSign`), since the torus classes correspond
under $`f_*` ({name}`TauCeti.MooreFreeLoopSpace.torusClassHom_map`). For the bundle projection
$`\pi : T^*Q \to Q` this computes the sign factor of the pullback of $`\eta_0` along
$`\mathcal{L}\pi : \mathcal{L}T^*Q \to \mathcal{L}Q`, the transfer of local systems in the Viterbo
isomorphism.

The torus class, and so the torus sign, is defined for spaces $`Q` in the lowest universe, as the
singular torus class {name}`TauCeti.freeLoopTorusClassHom` is.

## Main definitions

* {forward}`TauCeti.MooreFreeLoopSpace.torusSignCharacter`, applied to $`c` and $`\gamma`: the
  character $`\pi_1(\mathcal{L}Q, \gamma) \to \mathbb{Z}^\times` (a monoid homomorphism) sending a
  loop of free loops to $`(-1)^{c(\text{torus class})}`.
* {forward}`TauCeti.RankOneLocalSystem.torusSign`, applied to $`R`, $`c` and $`\gamma`: the
  rank-one local system on $`(\mathcal{L}Q, \gamma)` with this monodromy, read in $`R^x`.

## Main results

* {forward}`TauCeti.RankOneLocalSystem.torusSign_ρ_apply`,
  {forward}`TauCeti.RankOneLocalSystem.monodromy_torusSign`: its action and its monodromy.
* {forward}`TauCeti.RankOneLocalSystem.torusSign_zero`,
  {forward}`TauCeti.RankOneLocalSystem.torusSign_add`,
  {forward}`TauCeti.RankOneLocalSystem.inv_torusSign`: it is additive in $`c` and its own inverse.
* {forward}`TauCeti.RankOneLocalSystem.torusSign_eq_one_iff`,
  {forward}`TauCeti.RankOneLocalSystem.torusSign_const_eq_one_iff`: when it is trivial, and at a
  constant loop in terms of the Hurewicz classes of $`\pi_2`.
* {forward}`TauCeti.RankOneLocalSystem.pullback_constMap_torusSign`: it is trivial along the
  constant loops.
* {forward}`TauCeti.RankOneLocalSystem.torusSign_ρ_rotationLoop`: it is trivial along the rotation
  of every loop.
* {forward}`TauCeti.MooreFreeLoopSpace.torusSignCharacter_comp_mapOfEq`,
  {forward}`TauCeti.RankOneLocalSystem.pullback_map_torusSign`: it is natural under free loop maps.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §§1.5 and 4.1.
* M. Abouzaid, _Symplectic cohomology and Viterbo's theorem_, in *Free loop spaces in geometry and
  topology*, IRMA Lect. Math. Theor. Phys. 24, EMS (2015), §§5–6 (the local system on the free
  loop space in the Viterbo isomorphism).
-/

public section

noncomputable section

namespace TauCeti

open AlgebraicTopology MooreFreeLoopSpace

variable {Q : Type} [TopologicalSpace Q] (R : Type*) [CommRing R]
  (c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of Q) →+
    ZMod 2)

namespace MooreFreeLoopSpace

/-- *The torus sign character* of an additive map $`c : H_2(Q; \mathbb{Z}) \to \mathbb{Z}/2` at a
free Moore loop {lean}`γ`: the character of $`\pi_1(\mathcal{L}Q, \gamma)` sending a loop of free
loops to $`(-1)^c(a)`, where $`a` is the class of the torus it sweeps out. -/
def torusSignCharacter (γ : MooreFreeLoopSpace Q) :
    FundamentalGroup (MooreFreeLoopSpace Q) γ →* ℤˣ where
  toFun g := (-1 : ℤˣ) ^ c (γ.torusClassHom (Additive.ofMul g))
  map_one' := by rw [ofMul_one, map_zero, map_zero, uzpow_zero]
  map_mul' g h := by rw [ofMul_mul, map_add, map_add, uzpow_add]

@[simp]
theorem torusSignCharacter_apply (γ : MooreFreeLoopSpace Q)
    (g : FundamentalGroup (MooreFreeLoopSpace Q) γ) :
    torusSignCharacter c γ g = (-1 : ℤˣ) ^ c (γ.torusClassHom (Additive.ofMul g)) :=
  (rfl)

/-- The torus sign character is trivial exactly when {lean}`c` vanishes on the torus classes of all
loops of free loops at {lean}`γ`. -/
theorem torusSignCharacter_eq_one_iff (γ : MooreFreeLoopSpace Q) :
    torusSignCharacter c γ = 1 ↔ ∀ g, c (γ.torusClassHom (Additive.ofMul g)) = 0 := by
  simp only [MonoidHom.ext_iff, torusSignCharacter_apply, MonoidHom.one_apply,
    neg_one_uzpow_eq_one_iff]

/-- *The torus sign character is natural under free loop maps*: precomposed with the map that the
free loop map of $`f : P \to Q` induces on fundamental groups, the torus sign character of {lean}`c`
is the torus sign character of $`c \circ f_*`, where $`f_*` is the push-forward along {lean}`f` on
$`H_2(-; \mathbb{Z})`. -/
theorem torusSignCharacter_comp_mapOfEq {P : Type} [TopologicalSpace P] (f : C(P, Q))
    {γ : MooreFreeLoopSpace P} {δ : MooreFreeLoopSpace Q} (hf : map f γ = δ) :
    (torusSignCharacter c δ).comp (FundamentalGroup.mapOfEq (map f) hf) =
      torusSignCharacter (c.comp (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom f)).hom.toAddMonoidHom) γ :=
  MonoidHom.ext fun g ↦ by simp [torusClassHom_map f hf]

end MooreFreeLoopSpace

namespace RankOneLocalSystem

/-- *The torus sign local system* of an additive map $`c : H_2(Q; \mathbb{Z}) \to \mathbb{Z}/2` at a
free Moore loop {lean}`γ`: the rank-one local system on $`(\mathcal{L}Q, \gamma)`, with coefficients
in {lean}`R`, along which a loop of free loops acts by $`(-1)^c(a)`, where $`a` is the class of the
torus it sweeps out. For {lean}`c` the pairing with the second Stiefel–Whitney class of a manifold
{lean}`Q`, this is the sign factor $`\sigma` of the degree-zero Viterbo twist on the free loop space
of {lean}`Q`. -/
def torusSign (γ : MooreFreeLoopSpace Q) : RankOneLocalSystem (MooreFreeLoopSpace Q) γ R :=
  ofMonodromy ((Units.map (Int.castRingHom R).toMonoidHom).comp (torusSignCharacter c γ))

variable {R}

theorem torusSign_def (γ : MooreFreeLoopSpace Q) :
    torusSign R c γ =
      ofMonodromy ((Units.map (Int.castRingHom R).toMonoidHom).comp (torusSignCharacter c γ)) :=
  (rfl)

/-- *The action on the torus sign*: a Moore loop {lean}`Λ` of free loops acts by $`(-1)^c(a)`, read
in $`R^x`, where $`a` is the torus class of {lean}`Λ`. -/
theorem torusSign_ρ_apply (γ : MooreFreeLoopSpace Q)
    (Λ : MooreLoopSpace (MooreFreeLoopSpace Q) γ) :
    (torusSign R c γ).ρ Λ = Units.map (Int.castRingHom R).toMonoidHom
      ((-1 : ℤˣ) ^ c (γ.torusClassHom
        (Additive.ofMul (MooreLoopSpace.fundamentalGroupHom γ Λ)))) := by
  rw [torusSign_def, ofMonodromy_unitsMap_comp_ρ_apply, torusSignCharacter_apply]

/-- The monodromy of the torus sign is the torus sign character, read in $`R^x`. -/
@[simp]
theorem monodromy_torusSign (γ : MooreFreeLoopSpace Q) :
    (torusSign R c γ).monodromy =
      (Units.map (Int.castRingHom R).toMonoidHom).comp (torusSignCharacter c γ) :=
  monodromy_ofMonodromy _

/-- The torus sign of the zero map is trivial. -/
@[simp]
theorem torusSign_zero (γ : MooreFreeLoopSpace Q) : torusSign R 0 γ = 1 :=
  RankOneLocalSystem.ext <| MonoidHom.ext fun Λ ↦ by simp [torusSign_ρ_apply]

/-- *The torus sign is additive in the class*: $`\sigma_{c + c'} = \sigma_c \otimes \sigma_{c'}`. -/
theorem torusSign_add
    (c' : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of Q) →+ ZMod 2) (γ : MooreFreeLoopSpace Q) :
    torusSign R (c + c') γ = torusSign R c γ * torusSign R c' γ :=
  RankOneLocalSystem.ext <| MonoidHom.ext fun Λ ↦ by
    simp [torusSign_ρ_apply, uzpow_add]

/-- *The torus sign is its own inverse.* -/
@[simp]
theorem inv_torusSign (γ : MooreFreeLoopSpace Q) : (torusSign R c γ)⁻¹ = torusSign R c γ :=
  inv_ofMonodromy_unitsMap_comp _

/-- *The torus sign is trivial exactly when {lean}`c` vanishes on the torus classes at {lean}`γ`, or
$`2 = 0` in {lean}`R`.* -/
theorem torusSign_eq_one_iff (γ : MooreFreeLoopSpace Q) :
    torusSign R c γ = 1 ↔
      (∀ g, c (γ.torusClassHom (Additive.ofMul g)) = 0) ∨ (2 : R) = 0 := by
  rw [torusSign_def, ofMonodromy_unitsMap_comp_eq_one_iff, torusSignCharacter_eq_one_iff]

/-- *Over a ring of characteristic two the torus sign is trivial.* -/
theorem torusSign_eq_one_of_two_eq_zero (h2 : (2 : R) = 0) (γ : MooreFreeLoopSpace Q) :
    torusSign R c γ = 1 :=
  (torusSign_eq_one_iff c γ).2 (.inr h2)

/-- *At a constant loop the torus sign sees exactly the spherical classes*: the torus sign at the
constant loop at {lean}`x` is trivial exactly when {lean}`c` vanishes on the Hurewicz classes of
$`\pi_2(Q, x)`, or $`2 = 0` in {lean}`R`. The torus classes of loops of free loops at a constant
loop are the Hurewicz classes of $`\pi_2(Q, x)`
({name}`TauCeti.MooreFreeLoopSpace.range_torusClassHom_const`). -/
theorem torusSign_const_eq_one_iff (x : Q) :
    torusSign R c (const x) = 1 ↔
      (∀ a : HomotopyGroup (Fin 2) Q x,
        c (HomotopyGroup.hurewiczIntHom Q x 1 (Additive.ofMul a)) = 0) ∨ (2 : R) = 0 := by
  have h := congrArg (fun S ↦ ∀ y ∈ S, c y = 0) (range_torusClassHom_const x)
  simp only [AddMonoidHom.mem_range, forall_exists_index, forall_apply_eq_imp_iff] at h
  rw [← Additive.ofMul.forall_congr_right, ← Additive.ofMul.forall_congr_right] at h
  exact (torusSign_eq_one_iff c _).trans (or_congr_left h.to_iff)

/-- *Along the constant loops the torus sign is trivial*: its pullback along the inclusion
$`Q \to \mathcal{L}Q` of the constant loops is the trivial local system, since a loop of constant
loops sweeps out a degenerate torus. -/
@[simp]
theorem pullback_constMap_torusSign (x : Q) :
    pullback (constMap Q) (constMap_apply x) (torusSign R c (const x)) = 1 :=
  RankOneLocalSystem.ext <| MonoidHom.ext fun δ ↦ by
    simp [torusSign_ρ_apply, MooreLoopSpace.fundamentalGroupHom_map]

/-- *The torus sign is trivial along the rotation of every loop*: rotating a free loop once
around itself sweeps out a torus that factors through the circle, so its class vanishes
({name}`TauCeti.MooreFreeLoopSpace.torusClassHom_fundamentalGroupHom_rotationLoop`). -/
@[simp]
theorem torusSign_ρ_rotationLoop (γ : MooreFreeLoopSpace Q) :
    (torusSign R c γ).ρ γ.rotationLoop = 1 := by
  rw [torusSign_ρ_apply, torusClassHom_fundamentalGroupHom_rotationLoop, map_zero, uzpow_zero,
    map_one]

/-- *The torus sign is natural under free loop maps*: the pullback of the torus sign of {lean}`c`
along the free loop map of $`f : P \to Q` ({name}`TauCeti.MooreFreeLoopSpace.map`) is the torus sign
of $`c \circ f_*`, where $`f_*` is the push-forward along {lean}`f` on $`H_2(-; \mathbb{Z})`. A loop
of free loops of {lean}`P` and its image sweep out tori whose classes correspond under $`f_*`. -/
theorem pullback_map_torusSign {P : Type} [TopologicalSpace P] (f : C(P, Q))
    {γ : MooreFreeLoopSpace P} {δ : MooreFreeLoopSpace Q} (hf : map f γ = δ) :
    pullback (map f) hf (torusSign R c δ) =
      torusSign R (c.comp (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom f)).hom.toAddMonoidHom) γ :=
  RankOneLocalSystem.ext <| MonoidHom.ext fun Λ ↦ by
    simp [torusSign_ρ_apply, torusClassHom_map f hf]

/-- *The torus sign is defined over $`\mathbb{Z}`*: extending its coefficients along a ring
homomorphism {lean}`φ : R →+* R'` gives the torus sign with coefficients in {lean}`R'`. -/
@[simp]
theorem mapRingHom_torusSign {R' : Type*} [CommRing R'] (φ : R →+* R')
    (γ : MooreFreeLoopSpace Q) : mapRingHom φ (torusSign R c γ) = torusSign R' c γ :=
  mapRingHom_ofMonodromy_unitsMap_comp φ _

end RankOneLocalSystem

end TauCeti
