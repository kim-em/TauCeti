/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.Family.Monodromy
public import TauCeti.AlgebraicTopology.DGLocalSystem.Regular
public import TauCeti.RepresentationTheory.LeftRegular
import scripts.DocRoles

set_option doc.verso true

/-!
# Pulling back the regular DG local system along a map that moves the basepoint

The chains $`C_*(\Omega_a B; R)` on the Moore loops at $`a` are a right DG module over themselves,
the regular DG local system at $`a`. When $`B` is aspherical at $`a`, its homology is the left
regular representation of $`\pi_1(B, a)` on the group ring $`R[\pi_1(B, a)]`
({name}`TauCeti.regularCohomologyRepresentationEquiv`, in
{module}`TauCeti.AlgebraicTopology.DGLocalSystem.Regular`).

Pull it back along a map $`f : B' \to B`, changing its basepoint to $`f(y)` along a Moore path
$`\delta` from $`a` as {name}`TauCeti.DGLocalSystemFamily.pullbackBasepointChange` does. By
{name}`TauCeti.DGLocalSystem.pullbackBasepointChangeCohomologyRepresentationEquiv`, the homology of
the result is $`R[\pi_1(B, a)]`, on which $`\pi_1(B', y)` acts by left multiplication through
$`\psi = (\delta\text{-conjugation}) \circ f_* : \pi_1(B', y) \to \pi_1(B, a)`
({forward}`TauCeti.DGLocalSystem.pullbackBasepointChangeLeftRegularEquiv`). When $`\psi` is
injective this is the free representation of $`\pi_1(B', y)` on the cosets of the image of $`\psi`
({forward}`TauCeti.DGLocalSystem.pullbackBasepointChangeRegularFreeEquiv`, from
{name}`Representation.freeEquivLeftRegularComp`): the homology of the pulled-back regular system is
a free module over $`R[\pi_1(B', y)]` with one generator for each coset. These statements hold for
any DG local system whose homology is the regular representation
({forward}`TauCeti.DGLocalSystem.pullbackBasepointChangeFreeEquiv`). The case of a map of degree
$`d` of the circle is in
{module -checked}`TauCeti.AlgebraicTopology.DGLocalSystem.Path.Family.Circle`.

## Main definitions

* {forward}`TauCeti.DGLocalSystem.pullbackBasepointChangeLeftRegularEquiv`: the pullback of a DG
  local system with regular homology along a map moving the basepoint is the regular representation
  restricted along $`\psi`.
* {forward}`TauCeti.DGLocalSystem.pullbackBasepointChangeFreeEquiv`,
  {forward}`TauCeti.DGLocalSystem.pullbackBasepointChangeRegularFreeEquiv`: when $`\psi` is
  injective, it is free on the cosets of the image of $`\psi`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §1.4.
-/

public section

noncomputable section

open CategoryTheory MonoidAlgebra
open scoped Topology

namespace TauCeti

universe u

variable {B B' : Type u} [TopologicalSpace B] [TopologicalSpace B'] (R : Type u) [CommRing R]

namespace DGLocalSystem

universe v

variable {R} (f : C(B', B)) (y : B') {a : B}
  (M : DGRightModuleCat.{u, u, v} (loopChain_isDGAlgebra B a R))
  (δ : MoorePathBetween B a (f y))

/-- *The pullback of a DG local system with regular homology along a map moving the basepoint.* Let
{lean}`M` be a DG local system at {lean}`a` whose homology is the left regular representation of
$`\pi_1(B, a)`, through {lean}`σ`; for instance the regular system of an aspherical space
({name}`TauCeti.regularCohomologyRepresentationEquiv`). Let $`f : B' \to B` be a map, {lean}`y` a
point of {lean}`B'` and {lean}`δ` a Moore path from {lean}`a` to {lean}`f y`. Changing the basepoint
of {lean}`M` to {lean}`f y` and pulling back along {lean}`f` gives a DG local system at {lean}`y`
whose homology is $`R[\pi_1(B, a)]`, on which $`\pi_1(B', y)` acts by left multiplication through
$`\psi = (\delta\text{-conjugation}) \circ f_* : \pi_1(B', y) \to \pi_1(B, a)`. -/
def pullbackBasepointChangeLeftRegularEquiv
    (σ : (Representation.leftRegular R (FundamentalGroup B a)).Equiv
      M.isDGRightModule.cohomologyRepresentation) :
    Representation.Equiv ((Representation.leftRegular R (FundamentalGroup B a)).comp
        ((FundamentalGroup.fundamentalGroupMulEquivOfPath δ.toPath).symm.toMonoidHom.comp
          (FundamentalGroup.map f y)))
      (((pullback R f rfl).obj
        ((basepointChange R a (f y)).obj M)).isDGRightModule).cohomologyRepresentation :=
  let ψ := (FundamentalGroup.fundamentalGroupMulEquivOfPath δ.toPath).symm.toMonoidHom.comp
    (FundamentalGroup.map f y)
  (Representation.Equiv.mk (ρ := (Representation.leftRegular R (FundamentalGroup B a)).comp ψ)
    (σ := M.isDGRightModule.cohomologyRepresentation.comp ψ) σ.toLinearEquiv
      fun g ↦ σ.isIntertwining' (ψ g)).trans
    (pullbackBasepointChangeCohomologyRepresentationEquiv f y M δ).symm

/-- The equivalence is {lean}`σ` followed by the inverse of
{name}`TauCeti.DGLocalSystem.pullbackBasepointChangeCohomologyRepresentationEquiv`. -/
@[simp]
theorem pullbackBasepointChangeLeftRegularEquiv_apply
    (σ : (Representation.leftRegular R (FundamentalGroup B a)).Equiv
      M.isDGRightModule.cohomologyRepresentation)
    (x : MonoidAlgebra R (FundamentalGroup B a)) :
    pullbackBasepointChangeLeftRegularEquiv f y M δ σ x =
      (pullbackBasepointChangeCohomologyRepresentationEquiv f y M δ).symm (σ x) :=
  (rfl)

/-- *The pullback of a DG local system with regular homology along a $`\pi_1`-injective map is
free.* With the notation of {name}`TauCeti.DGLocalSystem.pullbackBasepointChangeLeftRegularEquiv`,
if $`\psi : \pi_1(B', y) \to \pi_1(B, a)` is injective, the homology of the pullback is the free
representation of $`\pi_1(B', y)` on the cosets $`\pi_1(B, a) / \psi(\pi_1(B', y))`. -/
def pullbackBasepointChangeFreeEquiv
    (σ : (Representation.leftRegular R (FundamentalGroup B a)).Equiv
      M.isDGRightModule.cohomologyRepresentation)
    (hψ : Function.Injective ((FundamentalGroup.fundamentalGroupMulEquivOfPath
      δ.toPath).symm.toMonoidHom.comp (FundamentalGroup.map f y))) :
    Representation.Equiv (Representation.free R (FundamentalGroup B' y) (FundamentalGroup B a ⧸
        ((FundamentalGroup.fundamentalGroupMulEquivOfPath δ.toPath).symm.toMonoidHom.comp
          (FundamentalGroup.map f y)).range))
      (((pullback R f rfl).obj
        ((basepointChange R a (f y)).obj M)).isDGRightModule).cohomologyRepresentation :=
  (Representation.freeEquivLeftRegularComp R _ hψ).trans
    (pullbackBasepointChangeLeftRegularEquiv f y M δ σ)

/-- The generator {lean}`single q (single g r)` of the free representation on the cosets corresponds
to the monomial $`\operatorname{single}(\psi(g) \cdot \operatorname{out}(q)^{-1}, r)` of
$`R[\pi_1(B, a)]`, where $`\psi = (\delta\text{-conjugation}) \circ f_*`.
-/
theorem pullbackBasepointChangeFreeEquiv_single
    (σ : (Representation.leftRegular R (FundamentalGroup B a)).Equiv
      M.isDGRightModule.cohomologyRepresentation)
    (hψ : Function.Injective ((FundamentalGroup.fundamentalGroupMulEquivOfPath
      δ.toPath).symm.toMonoidHom.comp (FundamentalGroup.map f y)))
    (q : FundamentalGroup B a ⧸
      ((FundamentalGroup.fundamentalGroupMulEquivOfPath δ.toPath).symm.toMonoidHom.comp
        (FundamentalGroup.map f y)).range)
    (g : FundamentalGroup B' y) (r : R) :
    pullbackBasepointChangeFreeEquiv f y M δ σ hψ (Finsupp.single q (single g r)) =
      pullbackBasepointChangeLeftRegularEquiv f y M δ σ
        (single ((FundamentalGroup.fundamentalGroupMulEquivOfPath δ.toPath).symm
          (FundamentalGroup.map f y g) * q.out⁻¹) r) :=
  congrArg (pullbackBasepointChangeLeftRegularEquiv f y M δ σ)
    (Representation.freeEquivLeftRegularComp_single R _ hψ q g r)

variable (R) in
/-- *The pullback of the regular DG local system along a $`\pi_1`-injective map is free.* Let
{lean}`B` be aspherical at {lean}`a`, $`f : B' \to B` a map, {lean}`y` a point of {lean}`B'` and
{lean}`δ` a Moore path from {lean}`a` to {lean}`f y`, such that
$`\psi = (\delta\text{-conjugation}) \circ f_* : \pi_1(B', y) \to \pi_1(B, a)` is injective.
Changing the basepoint of the regular DG local system $`C_*(\Omega_a B; R)` to {lean}`f y` and
pulling back along {lean}`f` gives a DG local system at {lean}`y` whose homology is the free
representation of $`\pi_1(B', y)` on the cosets $`\pi_1(B, a) / \psi(\pi_1(B', y))`. -/
def pullbackBasepointChangeRegularFreeEquiv (hB : ∀ n : ℕ, Subsingleton (π_ (n + 2) B a))
    (hψ : Function.Injective ((FundamentalGroup.fundamentalGroupMulEquivOfPath
      δ.toPath).symm.toMonoidHom.comp (FundamentalGroup.map f y))) :
    Representation.Equiv (Representation.free R (FundamentalGroup B' y) (FundamentalGroup B a ⧸
        ((FundamentalGroup.fundamentalGroupMulEquivOfPath δ.toPath).symm.toMonoidHom.comp
          (FundamentalGroup.map f y)).range))
      (IsDGRightModule.cohomologyRepresentation ((pullback R f rfl).obj
        ((basepointChange R a (f y)).obj (DGRightModuleCat.of
          (loopChain_isDGAlgebra B a R).isDGRightModule))).isDGRightModule) :=
  pullbackBasepointChangeFreeEquiv f y _ δ (regularCohomologyRepresentationEquiv R hB) hψ

variable (R) in
/-- The generator {lean}`single q (single g r)` of the free representation on the cosets corresponds
to the monomial $`\operatorname{single}(\psi(g) \cdot \operatorname{out}(q)^{-1}, r)` of
$`R[\pi_1(B, a)]`, where $`\psi = (\delta\text{-conjugation}) \circ f_*`; by
{name}`TauCeti.regularCohomologyRepresentationEquiv_single`, it is {lean}`r` times the class of
$`[\mathcal{l}] \otimes [\delta]` in the homology of the pullback, for $`\mathcal{l}` a loop at
{lean}`a` of class $`\operatorname{out}(q) \cdot \psi(g)^{-1}`. -/
theorem pullbackBasepointChangeRegularFreeEquiv_single
    (hB : ∀ n : ℕ, Subsingleton (π_ (n + 2) B a))
    (hψ : Function.Injective ((FundamentalGroup.fundamentalGroupMulEquivOfPath
      δ.toPath).symm.toMonoidHom.comp (FundamentalGroup.map f y)))
    (q : FundamentalGroup B a ⧸
      ((FundamentalGroup.fundamentalGroupMulEquivOfPath δ.toPath).symm.toMonoidHom.comp
        (FundamentalGroup.map f y)).range)
    (g : FundamentalGroup B' y) (r : R) :
    pullbackBasepointChangeRegularFreeEquiv R f y δ hB hψ (Finsupp.single q (single g r)) =
      pullbackBasepointChangeLeftRegularEquiv f y _ δ (regularCohomologyRepresentationEquiv R hB)
        (single ((FundamentalGroup.fundamentalGroupMulEquivOfPath δ.toPath).symm
          (FundamentalGroup.map f y g) * q.out⁻¹) r) :=
  pullbackBasepointChangeFreeEquiv_single f y _ δ _ hψ q g r

end DGLocalSystem

end TauCeti
