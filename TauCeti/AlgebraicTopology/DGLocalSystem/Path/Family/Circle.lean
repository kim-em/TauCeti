/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.Family.Regular
public import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup
public import TauCeti.AlgebraicTopology.UniversalCover.Circle.HigherHomotopy
import scripts.DocRoles

set_option doc.verso true

/-!
# Pulling the regular DG local system of the circle back along a map of degree $`d`

The homology of the regular DG local system $`C_*(\Omega_a S^1; R)` of the circle is the group ring
$`R[\pi_1(S^1, a)] = R[t, t^{-1}]` with the left regular representation
({name}`TauCeti.regularCohomologyRepresentationEquiv`), where $`t` is the element of winding number
one of $`\pi_1(S^1, a)`, as a monomial of the group ring. This identification inverts group
elements: the monomial $`t^i` is the homology class of a loop of winding number $`-i`
({name}`TauCeti.regularCohomologyRepresentationEquiv_single`). Let $`f : S^1 \to S^1` be a map of
degree $`d`, that is, multiplying winding numbers by $`d` on fundamental groups, $`y` a point and
$`\delta` a Moore path from $`a` to $`f(y)`. The pullback of the regular system along $`f`, with its
basepoint changed to $`f(y)` along $`\delta` as
{name}`TauCeti.DGLocalSystemFamily.pullbackBasepointChange` does, has homology $`R[t, t^{-1}]` as a
module through $`t \mapsto t^d`
({name}`TauCeti.DGLocalSystem.pullbackBasepointChangeLeftRegularEquiv`). For $`d \ne 0` this is free
of rank $`|d|` over $`R[\pi_1(S^1, y)]`, with basis $`1, t, \ldots, t^{|d| - 1}`
({forward}`TauCeti.DGLocalSystem.pullbackBasepointChangeRegularCircleFreeEquiv`), from
{name}`Representation.freeEquivLeftRegularCompOfZPowers`: every integer is uniquely $`d k + i` with
$`0 \le i < |d|`. For $`d = 2` this is the basis $`1, t`.

No condition relates $`f` to the basepoints: the map may move the basepoint $`a`, and changing the
basepoint along $`\delta` preserves winding numbers
({name}`AddCircle.windingNumberIso_fundamentalGroupMulEquivOfPath`), so the answer depends only on
the degree. The case of $`z \mapsto z^2` on the unit circle, which fixes the basepoint, is
{name (scope := "TauCeti.AlgebraicTopology.DGLocalSystem.SquareMap")}`TauCeti.Circle.bijective_cohomologyMap_loopChainMap_sq_add_mul`.

## Main definitions

* {forward}`TauCeti.DGLocalSystem.pullbackBasepointChangeCircleFreeEquiv`: the pullback along a map
  of degree $`d \ne 0` of a DG local system on the circle with regular homology is free of rank
  $`|d|`.
* {forward}`TauCeti.DGLocalSystem.pullbackBasepointChangeRegularCircleFreeEquiv`: the case of the
  regular DG local system.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §1.4.
-/

public section

noncomputable section

open CategoryTheory MonoidAlgebra

namespace TauCeti

namespace DGLocalSystem

universe v

variable {p : ℝ} [Fact (0 < p)] {R : Type} [CommRing R] (f : C(AddCircle p, AddCircle p))
  (y : AddCircle p) {a : AddCircle p}

/-- *The pullback along a map of degree {lean}`d` of a DG local system on the circle with regular
homology is free of rank $`|d|`.* Let {lean}`M` be a DG local system at {lean}`a` on the circle
whose homology is the left regular representation of $`\pi_1(S^1, a)`, through {lean}`σ`. Let
{lean}`f` be a map of the circle of degree $`d \ne 0`, {lean}`y` a point and {lean}`δ` a Moore path
from {lean}`a` to {lean}`f y`. Changing the basepoint of {lean}`M` to {lean}`f y` and pulling back
along {lean}`f` gives a DG local system at {lean}`y` whose homology is the free representation of
$`\pi_1(S^1, y)` on {lean}`Fin d.natAbs`. The generator $`i` corresponds to the monomial $`t^i` of
$`R[\pi_1(S^1, a)]`, for $`t` the element of winding number one of $`\pi_1(S^1, a)`
({forward}`TauCeti.DGLocalSystem.pullbackBasepointChangeCircleFreeEquiv_single`). -/
def pullbackBasepointChangeCircleFreeEquiv
    (M : DGRightModuleCat.{0, 0, v} (loopChain_isDGAlgebra (AddCircle p) a R))
    (σ : (Representation.leftRegular R (FundamentalGroup (AddCircle p) a)).Equiv
      M.isDGRightModule.cohomologyRepresentation)
    (δ : MoorePathBetween (AddCircle p) a (f y)) {d : ℤ} (hd : d ≠ 0)
    (hf : ∀ g, AddCircle.windingNumber (FundamentalGroup.map f y g) =
      d * AddCircle.windingNumber g) :
    (Representation.free R (FundamentalGroup (AddCircle p) y) (Fin d.natAbs)).Equiv
      (((pullback R f rfl).obj
        ((basepointChange R a (f y)).obj M)).isDGRightModule).cohomologyRepresentation :=
  (Representation.freeEquivLeftRegularCompOfZPowers R
    ((FundamentalGroup.fundamentalGroupMulEquivOfPath δ.toPath).symm.toMonoidHom.comp
      (FundamentalGroup.map f y)) (AddCircle.windingNumberIso y) (AddCircle.windingNumberIso a)
      hd fun g ↦ by
        -- Changing the basepoint along `δ` preserves winding numbers.
        have h := AddCircle.windingNumberIso_fundamentalGroupMulEquivOfPath (p := p) δ.toPath
          ((FundamentalGroup.fundamentalGroupMulEquivOfPath δ.toPath).symm
            (FundamentalGroup.map f y g))
        rw [MulEquiv.apply_symm_apply] at h
        rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, ← h]
        exact hf g).trans
    (pullbackBasepointChangeLeftRegularEquiv f y M δ σ)

/-- The generator {lean}`single i (single g r)` of the free representation corresponds to the
monomial $`r \psi(g) t^i` of $`R[\pi_1(S^1, a)]`, where
$`\psi = (\delta\text{-conjugation}) \circ f_*` and $`t` is the element of winding number one of
$`\pi_1(S^1, a)`. -/
@[simp]
theorem pullbackBasepointChangeCircleFreeEquiv_single
    (M : DGRightModuleCat.{0, 0, v} (loopChain_isDGAlgebra (AddCircle p) a R))
    (σ : (Representation.leftRegular R (FundamentalGroup (AddCircle p) a)).Equiv
      M.isDGRightModule.cohomologyRepresentation)
    (δ : MoorePathBetween (AddCircle p) a (f y)) {d : ℤ} (hd : d ≠ 0)
    (hf : ∀ g, AddCircle.windingNumber (FundamentalGroup.map f y g) =
      d * AddCircle.windingNumber g) (i : Fin d.natAbs) (g : FundamentalGroup (AddCircle p) y)
    (r : R) :
    pullbackBasepointChangeCircleFreeEquiv f y M σ δ hd hf (Finsupp.single i (single g r)) =
      pullbackBasepointChangeLeftRegularEquiv f y M δ σ
        (single ((FundamentalGroup.fundamentalGroupMulEquivOfPath δ.toPath).symm
          (FundamentalGroup.map f y g) * (AddCircle.windingNumberIso a).symm (.ofAdd (i : ℤ)))
          r) := by
  -- The equivalence is a composite (`Representation.Equiv.trans_apply`), whose first factor sends
  -- the generator to the monomial at the transversal point `ψ g * tⁱ`.
  exact congrArg (pullbackBasepointChangeLeftRegularEquiv f y M δ σ)
    (Representation.freeEquivLeftRegularCompOfZPowers_single R _ _ _ hd _ i g r)

/-- *The pullback of the regular DG local system of the circle along a map of degree {lean}`d`.* Let
{lean}`f` be a map of the circle of degree $`d \ne 0`, {lean}`y` a point and {lean}`δ` a Moore path
from {lean}`a` to {lean}`f y`. Changing the basepoint of the regular DG local system
$`C_*(\Omega_a S^1; R)` to {lean}`f y` and pulling back along {lean}`f` gives a DG local system at
{lean}`y` whose homology is the free representation of $`\pi_1(S^1, y)` on {lean}`Fin d.natAbs`: the
module $`R[t, t^{-1}]` through $`t \mapsto t^d`, free with basis $`1, t, \ldots, t^{|d| - 1}`, for
$`t` the element of winding number one of $`\pi_1(S^1, a)`. Through
{name}`TauCeti.regularCohomologyRepresentationEquiv`, the generator
{forward_lean}`single i (single 1 1)` is the class of $`[\mathcal{l}] \otimes [\delta]` in the
homology of the pullback, for $`\mathcal{l}` a loop at {lean}`a` of winding number $`-i`, that is,
the image of the class of $`\mathcal{l}` under $`m \mapsto m \otimes [\delta]`
({name}`TauCeti.tensorPathChainPointCohomologyEquiv`,
{forward}`TauCeti.DGLocalSystem.pullbackBasepointChangeRegularCircleFreeEquiv_single`). -/
def pullbackBasepointChangeRegularCircleFreeEquiv (δ : MoorePathBetween (AddCircle p) a (f y))
    {d : ℤ} (hd : d ≠ 0)
    (hf : ∀ g, AddCircle.windingNumber (FundamentalGroup.map f y g) =
      d * AddCircle.windingNumber g) :
    (Representation.free R (FundamentalGroup (AddCircle p) y) (Fin d.natAbs)).Equiv
      (IsDGRightModule.cohomologyRepresentation ((pullback R f rfl).obj
        ((basepointChange R a (f y)).obj (DGRightModuleCat.of
          (loopChain_isDGAlgebra (AddCircle p) a R).isDGRightModule))).isDGRightModule) :=
  pullbackBasepointChangeCircleFreeEquiv f y _
    (regularCohomologyRepresentationEquiv R fun _ ↦ inferInstance) δ hd hf

/-- The generator {lean}`single i (single g r)` of the free representation corresponds to the
monomial $`r \psi(g) t^i` of $`R[\pi_1(S^1, a)]`, where
$`\psi = (\delta\text{-conjugation}) \circ f_*` and $`t` is the element of winding number one of
$`\pi_1(S^1, a)`; by {name}`TauCeti.regularCohomologyRepresentationEquiv_single`, it is {lean}`r`
times the class of $`[\mathcal{l}] \otimes [\delta]` in the homology of the pullback, for
$`\mathcal{l}` a loop at {lean}`a` of class $`t^{-i} \psi(g)^{-1}`. -/
@[simp]
theorem pullbackBasepointChangeRegularCircleFreeEquiv_single
    (δ : MoorePathBetween (AddCircle p) a (f y)) {d : ℤ} (hd : d ≠ 0)
    (hf : ∀ g, AddCircle.windingNumber (FundamentalGroup.map f y g) =
      d * AddCircle.windingNumber g) (i : Fin d.natAbs) (g : FundamentalGroup (AddCircle p) y)
    (r : R) :
    pullbackBasepointChangeRegularCircleFreeEquiv (R := R) f y δ hd hf
        (Finsupp.single i (single g r)) =
      pullbackBasepointChangeLeftRegularEquiv f y _ δ
        (regularCohomologyRepresentationEquiv R fun _ ↦ inferInstance)
        (single ((FundamentalGroup.fundamentalGroupMulEquivOfPath δ.toPath).symm
          (FundamentalGroup.map f y g) * (AddCircle.windingNumberIso a).symm (.ofAdd (i : ℤ)))
          r) :=
  pullbackBasepointChangeCircleFreeEquiv_single f y _ _ δ hd hf i g r

end DGLocalSystem

end TauCeti
