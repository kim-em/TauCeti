/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.UniversalCover.Classification.Monodromy.Classes
public import TauCeti.AlgebraicTopology.UniversalCover.Classification.Pullback
public import TauCeti.AlgebraicTopology.FundamentalGroup.Homeomorph.Path
import scripts.DocRoles

set_option doc.verso true

/-!
# Monodromy classes of pulled-back covers

Pulling a connected cover back along a homeomorphism $`h : X \simeq_{t} Y` with $`h(x) = y`
precomposes its numbered monodromy with the induced isomorphism
$`\pi_1(X, x) \simeq_{*} \pi_1(Y, y)`
({name}`TauCeti.ConnectedFiberNumberedCover.monodromyRepresentation_pullback`), so on conjugacy
classes the monodromy class of the pullback is the pullback of the monodromy class
({forward}`TauCeti.ConnectedCoverClass.monodromyClass_pullback`).

For a self-homeomorphism $`f` and a path $`\gamma` from the basepoint $`y` to $`f(y)`, pulling back
along $`f` while keeping the basepoint $`y` combines this with the change of basepoint along
$`\gamma` ({name}`TauCeti.ConnectedCoverClass.monodromyClass_basepointChange`): the monodromy class
is pulled back along the automorphism {name}`Homeomorph.homeomorphMulAutOfPath` of $`\pi_1(Y, y)`
determined by $`f` and $`\gamma`, which sends a loop to its image loop read back along $`\gamma`
({name}`Homeomorph.homeomorphMulAutOfPath_apply`).
This is the geometric side of the equivariance of monodromy for mapping classes.

## Main declarations

* {forward}`TauCeti.ConnectedCoverClass.monodromyClass_pullback`: the monodromy class of a pullback.
* {forward}`TauCeti.ConnectedCoverClass.monodromyClass_pullbackSelf`: the monodromy class of the
  pullback along a self-homeomorphism, at the original basepoint.

## References

* A. Hatcher, _Algebraic Topology_, Cambridge University Press, 2002, §1.3 (change of base for
  covering spaces and the action of the fundamental group on a fibre).
* B. Farb and D. Margalit, _A Primer on Mapping Class Groups_, Princeton University Press, 2012,
  §8.1 (the action of a homeomorphism on the fundamental group, read along a path).
-/

public section

namespace TauCeti

universe u

variable {X Y : TopCat.{u}} (h : X ≃ₜ Y) {x : X} {y : Y} (hx : h x = y) {n : ℕ}

namespace ConnectedCoverClass

/-- *The monodromy class of a pullback is the pullback of the monodromy class* along the
isomorphism $`\pi_1(X, x) \simeq_{*} \pi_1(Y, y)` induced by {lean}`h`. -/
@[simp]
theorem monodromyClass_pullback (C : ConnectedCoverClass y n) :
    (C.pullback h hx).monodromyClass =
      MonoidHom.ConjugacyClass.pullback (FundamentalGroup.homeomorphMulEquivOfEq h hx).toMonoidHom
        C.monodromyClass := by
  obtain ⟨c, rfl⟩ := C.exists_mk_forgetNumbering_eq
  rw [pullback_mk, ← ConnectedFiberNumberedCover.forgetNumbering_pullback]
  simp only [monodromyClass_mk_forgetNumbering,
    ConnectedFiberNumberedCover.monodromyRepresentation_pullback,
    MonoidHom.ConjugacyClass.pullback_conjugacyClass]

/-- *Monodromy class of the pullback along a self-homeomorphism.* Pulling a cover back along
{lean}`f` while keeping the basepoint {lean}`y` pulls its monodromy class back along the
automorphism of $`\pi_1(Y, y)` induced by {lean}`f` and read back along any path {lean}`γ` from
{lean}`y` to {lean}`f y`; the connected-component membership needed to keep the basepoint is
supplied by {lean}`γ`. -/
theorem monodromyClass_pullbackSelf {Y : Type u} [TopologicalSpace Y] {y : Y}
    (C : ConnectedCoverClass (X := TopCat.of Y) y n) (f : Y ≃ₜ Y) (γ : Path y (f y)) :
    (C.pullbackSelf f
        (pathComponent_subset_component y (mem_pathComponent_iff.2 ⟨γ⟩))).monodromyClass =
      MonoidHom.ConjugacyClass.pullback (f.homeomorphMulAutOfPath γ).toMonoidHom
        C.monodromyClass := by
  obtain ⟨c, rfl⟩ := mk_surjective C
  rw [pullbackSelf_mk, ← pullback_mk, ← basepointChange_mk,
    monodromyClass_pullback (X := TopCat.of Y) (Y := TopCat.of Y),
    monodromyClass_basepointChange (X := TopCat.of Y) (mk c) γ,
    ← MonoidHom.ConjugacyClass.pullback_comp]
  congr 1
  ext g
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    Homeomorph.homeomorphMulAutOfPath_apply, FundamentalGroup.homeomorphMulEquivOfEq_apply]
  erw [FundamentalGroup.mapOfEq_rfl]
  rfl

end ConnectedCoverClass

end TauCeti
