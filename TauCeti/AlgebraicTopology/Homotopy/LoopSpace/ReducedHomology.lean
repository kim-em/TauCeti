/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Colimits
public import TauCeti.AlgebraicTopology.Singular.Reduced
public import TauCeti.Topology.PathSpace.Moore.Comparison.HomotopyGroup
import scripts.DocRoles

set_option doc.verso true

/-!
# Reduced homology of double loop spaces and the first nonvanishing higher homotopy group

The reduced homology $`\tilde{H}_*(\Omega^2X)` of a double loop space is the kernel of the map
$`H_*(\Omega^2X) \to H_*(\mathrm{pt})` induced by the map to a point. This file proves the
degree-zero part of the statement that it detects the first nontrivial higher homotopy group
$`\pi_k(X, x)`, $`k \ge 2`, of a pointed space: the path components of $`\Omega^2X` are the elements
of $`\pi_2(X, x)`, so the reduced zeroth homology $`\tilde{H}_0(\Omega^2X; R)` is the coproduct of
copies of $`R` indexed by the nontrivial elements of $`\pi_2(X, x)`, the generator at $`a` being
$`[\gamma] - [1]` for a double loop $`\gamma` of class $`a`. If $`\pi_2(X, x)` is nontrivial,
$`\tilde{H}_0(\Omega^2X; R)` therefore contains a copy of $`R`; for $`R = \mathbb{Z}` this is an
infinite cyclic subgroup. Over a ring with the strong rank condition, such as a field or
$`\mathbb{Z}`, the rank of $`\tilde{H}_0(\Omega^2X; R)` is the number of nontrivial elements of
$`\pi_2(X, x)`, one less than its order when it is finite.

For context, the positive-degree part is proved in other files. In positive degrees reduced and
ordinary homology agree ({name}`TauCeti.reducedSingularHomologySuccIso`), and if $`\pi_j(X, x)`
vanishes for $`2 \le j < k` and $`k \ge 3`, then $`H_{k-2}(\Omega^2X; \mathbb{Z}) \cong \pi_k(X, x)`
by the Hurewicz theorem for the $`(k - 3)`-connected space $`\Omega^2X`: this is
{name (scope := "TauCeti.AlgebraicTopology.Homotopy.LoopSpace.FirstHomology")}`TauCeti.MooreLoopSpace.doubleFirstHomologyAddEquiv`
for $`k = 3` and
{name (scope := "TauCeti.AlgebraicTopology.Homotopy.LoopSpace.Hurewicz")}`TauCeti.MooreLoopSpace.doubleHomologyAddEquiv`
(or
{name (scope := "TauCeti.AlgebraicTopology.Homotopy.LoopSpace.Hurewicz")}`TauCeti.doubleLoopSpaceHomologyAddEquiv`)
for $`k \ge 4`.

These are the homological facts behind the first part of Proposition 5.11 of
Barraud--Damian--Humilière--Oancea. In the paper's argument, the map
$`i_{Q*} : H_*(Q; i_Q^*\mathcal{F}) \to H_*(\mathcal{L}_0Q; \mathcal{F})`, for the DG local system
$`\mathcal{F} = C_*(\Omega\mathcal{L}_0Q)`, is identified with the map
$`H_*(\Omega^2Q) \to H_*(\mathrm{pt})`, whose kernel is $`\tilde{H}_*(\Omega^2Q)`. The results of
this file are statements about $`\tilde{H}_0(\Omega^2Q)`; for the direct map of a Brown model, the
identification of $`\ker i_{Q^*}` with $`\tilde{H}_*(\Omega^2Q)` is
{name (scope := "TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.ConstantLoop")}`TauCeti.BrownModel.kernelHomologyMapDirectMapConstContractibleLoopIso`.
The kernel of the corresponding inclusion of total spaces of path fibrations is computed in
{module -checked}`TauCeti.AlgebraicTopology.Homotopy.LoopSpace.ConstantLoopKernel`. The case of the
sphere $`S^2` is
{name (scope := "TauCeti.AlgebraicTopology.Sphere.HomotopyGroup")}`TauCeti.MooreLoopSpace.doubleReducedHomology₀SphereIso`,
with the homotopy groups of spheres.

Both the fixed-interval double loop space $`\Omega(\Omega(X, x), \mathrm{refl}_x)` and the double
Moore loop space {name}`TauCeti.MooreLoopSpace` applied twice, $`\Omega^M(\Omega^M(X, x), 1)` are
treated. The statements with coefficients in a ring $`R` take $`R` and $`X` in the same universe, so
that $`R`-modules live in the universe of the space.

The path components of $`\Omega^2X` and $`\Omega^M\Omega^M X` are identified with the elements of
$`\pi_2(X, x)` by {name}`TauCeti.zerothHomotopyDoubleLoopSpaceEquiv` and
{name}`TauCeti.MooreLoopSpace.zerothHomotopyDoubleEquiv`.

## Main definitions

* {forward}`TauCeti.loopSpaceReducedHomology₀Iso`:
  $`\tilde{H}_0(\Omega(X, x); R) \cong \coprod_{a \in \pi_1(X, x), a \ne 1} R`.
* {forward}`TauCeti.doubleLoopSpaceReducedHomology₀Iso`,
  {forward}`TauCeti.MooreLoopSpace.doubleReducedHomology₀Iso`:
  $`\tilde{H}_0(\Omega^2X; R) \cong \coprod_{a \in \pi_2(X, x), a \ne 1} R`.

## Main results

* {forward}`TauCeti.exists_injective_loopSpaceReducedHomology₀`: if $`\pi_1(X, x)` is nontrivial,
  $`\tilde{H}_0(\Omega(X, x); R)` contains a copy of $`R`.
* {forward}`TauCeti.exists_injective_doubleLoopSpaceReducedHomology₀`,
  {forward}`TauCeti.MooreLoopSpace.exists_injective_doubleReducedHomology₀`: if $`\pi_2(X, x)` is
  nontrivial, the reduced zeroth homology of the double loop space with coefficients in a ring $`R`
  contains a copy of $`R`, so an infinite cyclic subgroup for $`R = \mathbb{Z}`.
* {forward}`TauCeti.rank_doubleLoopSpaceReducedHomology₀`,
  {forward}`TauCeti.MooreLoopSpace.rank_doubleReducedHomology₀`: over a ring with the strong rank
  condition, the rank of the reduced zeroth homology of the double loop space is the number of
  nontrivial elements of $`\pi_2(X, x)`; {forward}`TauCeti.finrank_doubleLoopSpaceReducedHomology₀`
  and {forward}`TauCeti.MooreLoopSpace.finrank_doubleReducedHomology₀` give $`|\pi_2(X, x)| - 1`
  when $`\pi_2(X, x)` is finite.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Proposition 5.11.
* A. Hatcher, _Algebraic Topology_, Proposition 2.7.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology HomotopyGroup
open scoped Topology Topology.Homotopy

namespace TauCeti

universe w v u

/-! ### Reduced zeroth homology -/

section DegreeZero

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Preadditive C]
  [CategoryWithHomology C] [HasKernels C] (R : C) {X : Type w} [TopologicalSpace X]

/-- *Reduced zeroth homology of a loop space.* $`\tilde{H}_0(\Omega(X, x); R)` is the coproduct of
copies of {lean}`R` indexed by the nontrivial elements of $`\pi_1(X, x)`. -/
def loopSpaceReducedHomology₀Iso (x : X) :
    (reducedSingularHomologyFunctor R 0).obj (TopCat.of (Ω X x)) ≅
      ∐ fun _ : {a : FundamentalGroup X x // a ≠ 1} ↦ R :=
  reducedSingularHomology₀IsoOfEquiv R (Y := TopCat.of (Ω X x)) (Path.refl x)
    zerothHomotopyLoopSpaceEquivFundamentalGroup
    (zerothHomotopyLoopSpaceEquivFundamentalGroup_mk (Path.refl x))

/-- The generator of {name}`TauCeti.loopSpaceReducedHomology₀Iso` at the class of a loop {lean}`γ`
is $`[\gamma]` minus the class of {lean}`Path.refl x`. -/
@[reassoc]
theorem ι_loopSpaceReducedHomology₀Iso_inv_ι (x : X) (γ : Ω X x)
    (h : zerothHomotopyLoopSpaceEquivFundamentalGroup (.mk γ) ≠ 1) :
    Sigma.ι (fun _ : {a : FundamentalGroup X x // a ≠ 1} ↦ R)
        ⟨zerothHomotopyLoopSpaceEquivFundamentalGroup (.mk γ), h⟩ ≫
        (loopSpaceReducedHomology₀Iso R x).inv ≫
          (reducedSingularHomologyι R 0).app (TopCat.of (Ω X x)) =
      singularHomology₀Section R (X := TopCat.of (Ω X x)) γ -
        singularHomology₀Section R (X := TopCat.of (Ω X x)) (Path.refl x) :=
  ι_reducedSingularHomology₀IsoOfEquiv_inv_ι R (Y := TopCat.of (Ω X x)) _ γ _ _ h

/-- *Reduced zeroth homology of the double loop space.* $`\tilde{H}_0(\Omega^2X; R)` is the
coproduct of copies of {lean}`R` indexed by the nontrivial elements of $`\pi_2(X, x)`. -/
def doubleLoopSpaceReducedHomology₀Iso (x : X) :
    (reducedSingularHomologyFunctor R 0).obj (TopCat.of (Ω (Ω X x) (Path.refl x))) ≅
      ∐ fun _ : {a : π_ 2 X x // a ≠ 1} ↦ R :=
  reducedSingularHomology₀IsoOfEquiv R (Y := TopCat.of (Ω (Ω X x) (Path.refl x)))
    (Path.refl (Path.refl x)) (zerothHomotopyDoubleLoopSpaceEquiv x)
    (zerothHomotopyDoubleLoopSpaceEquiv_mk_refl x)

/-- The generator of {name}`TauCeti.doubleLoopSpaceReducedHomology₀Iso` at the class of a double
loop {lean}`γ` is $`[\gamma] - [1]`. -/
@[reassoc]
theorem ι_doubleLoopSpaceReducedHomology₀Iso_inv_ι (x : X) (γ : Ω (Ω X x) (Path.refl x))
    (h : zerothHomotopyDoubleLoopSpaceEquiv x (.mk γ) ≠ 1) :
    Sigma.ι (fun _ : {a : π_ 2 X x // a ≠ 1} ↦ R)
        ⟨zerothHomotopyDoubleLoopSpaceEquiv x (.mk γ), h⟩ ≫
        (doubleLoopSpaceReducedHomology₀Iso R x).inv ≫
          (reducedSingularHomologyι R 0).app (TopCat.of (Ω (Ω X x) (Path.refl x))) =
      singularHomology₀Section R (X := TopCat.of (Ω (Ω X x) (Path.refl x))) γ -
        singularHomology₀Section R (X := TopCat.of (Ω (Ω X x) (Path.refl x)))
          (Path.refl (Path.refl x)) :=
  ι_reducedSingularHomology₀IsoOfEquiv_inv_ι R (Y := TopCat.of (Ω (Ω X x) (Path.refl x))) _ γ _
    _ h

namespace MooreLoopSpace

/-- *Reduced zeroth homology of the double Moore loop space.* $`\tilde{H}_0(\Omega^M\Omega^M X; R)`
is the coproduct of copies of {lean}`R` indexed by the nontrivial elements of $`\pi_2(X, x)`. -/
def doubleReducedHomology₀Iso (x : X) :
    (reducedSingularHomologyFunctor R 0).obj
        (TopCat.of (MooreLoopSpace (MooreLoopSpace X x) 1)) ≅
      ∐ fun _ : {a : π_ 2 X x // a ≠ 1} ↦ R :=
  reducedSingularHomology₀IsoOfEquiv R (Y := TopCat.of (MooreLoopSpace (MooreLoopSpace X x) 1))
    1 (zerothHomotopyDoubleEquiv x) (zerothHomotopyDoubleEquiv_mk_one x)

/-- The generator of {name}`TauCeti.MooreLoopSpace.doubleReducedHomology₀Iso` at the class of a
double Moore loop {lean}`γ` is $`[\gamma] - [1]`. -/
@[reassoc]
theorem ι_doubleReducedHomology₀Iso_inv_ι (x : X) (γ : MooreLoopSpace (MooreLoopSpace X x) 1)
    (h : zerothHomotopyDoubleEquiv x (.mk γ) ≠ 1) :
    Sigma.ι (fun _ : {a : π_ 2 X x // a ≠ 1} ↦ R) ⟨zerothHomotopyDoubleEquiv x (.mk γ), h⟩ ≫
        (doubleReducedHomology₀Iso R x).inv ≫
          (reducedSingularHomologyι R 0).app
            (TopCat.of (MooreLoopSpace (MooreLoopSpace X x) 1)) =
      singularHomology₀Section R (X := TopCat.of (MooreLoopSpace (MooreLoopSpace X x) 1)) γ -
        singularHomology₀Section R (X := TopCat.of (MooreLoopSpace (MooreLoopSpace X x) 1)) 1 :=
  ι_reducedSingularHomology₀IsoOfEquiv_inv_ι R
    (Y := TopCat.of (MooreLoopSpace (MooreLoopSpace X x) 1)) _ γ _ _ h

end MooreLoopSpace

end DegreeZero

/-! ### Statements with coefficients in a ring -/

section Ring

variable {R : Type u} [Ring R] {X : Type u} [TopologicalSpace X]

/-- If $`\pi_1(X, x)` is nontrivial, the reduced zeroth homology $`\tilde{H}_0(\Omega(X, x); R)`
contains a copy of {lean}`R`. -/
theorem exists_injective_loopSpaceReducedHomology₀ (x : X) [Nontrivial (π_ 1 X x)] :
    ∃ f : R →ₗ[R]
        (reducedSingularHomologyFunctor (ModuleCat.of R R) 0).obj (TopCat.of (Ω X x)),
      Function.Injective f := by
  have : Nontrivial (FundamentalGroup X x) :=
    pi1MulEquivFundamentalGroup.toEquiv.nontrivial_congr.1 inferInstance
  have : Nonempty {a : FundamentalGroup X x // a ≠ 1} :=
    nonempty_subtype.2 (exists_ne (1 : FundamentalGroup X x))
  exact ModuleCat.exists_injective_of_iso_sigma (loopSpaceReducedHomology₀Iso _ x)

/-- *The degree-zero homological input to Proposition 5.11 of Barraud--Damian--Humilière--Oancea
(case $`k = 2`).* If $`\pi_2(X, x)` is nontrivial, the reduced zeroth homology of the double loop
space with coefficients in {lean}`R`, the kernel of $`H_0(\Omega^2X; R) \to H_0(\mathrm{pt}; R)`,
contains a copy of {lean}`R`; for $`R = \mathbb{Z}` this is an infinite cyclic subgroup. This kernel
is identified with $`\ker i_{Q^*}` in degree zero by
{name (scope := "TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.ConstantLoop")}`TauCeti.BrownModel.kernelHomologyMapDirectMapConstContractibleLoopIso`.
-/
theorem exists_injective_doubleLoopSpaceReducedHomology₀ (x : X) [Nontrivial (π_ 2 X x)] :
    ∃ f : R →ₗ[R] (reducedSingularHomologyFunctor (ModuleCat.of R R) 0).obj
        (TopCat.of (Ω (Ω X x) (Path.refl x))),
      Function.Injective f :=
  have := nonempty_subtype.2 (exists_ne (1 : π_ 2 X x))
  ModuleCat.exists_injective_of_iso_sigma (doubleLoopSpaceReducedHomology₀Iso _ x)

namespace MooreLoopSpace

/-- *The degree-zero homological input to Proposition 5.11 of Barraud--Damian--Humilière--Oancea
(case $`k = 2`), for Moore double loops.* If $`\pi_2(X, x)` is nontrivial, the reduced zeroth
homology of the double Moore loop space with coefficients in {lean}`R` contains a copy of {lean}`R`;
for $`R = \mathbb{Z}` this is an infinite cyclic subgroup. -/
theorem exists_injective_doubleReducedHomology₀ (x : X) [Nontrivial (π_ 2 X x)] :
    ∃ f : R →ₗ[R] (reducedSingularHomologyFunctor (ModuleCat.of R R) 0).obj
        (TopCat.of (MooreLoopSpace (MooreLoopSpace X x) 1)),
      Function.Injective f :=
  have := nonempty_subtype.2 (exists_ne (1 : π_ 2 X x))
  ModuleCat.exists_injective_of_iso_sigma (doubleReducedHomology₀Iso _ x)

end MooreLoopSpace

end Ring

/-! ### The rank of reduced zeroth homology -/

section Rank

variable {R : Type u} [Ring R] [StrongRankCondition R] {X : Type u} [TopologicalSpace X]

/-- *The rank of the reduced zeroth homology of the double loop space* is the number of nontrivial
elements of $`\pi_2(X, x)`: with coefficients in a ring with the strong rank condition, such as a
field or $`\mathbb{Z}`, $`\tilde{H}_0(\Omega^2X; R)` is free on the classes $`[\gamma] - [1]`, one
for each nontrivial element of $`\pi_2(X, x)`. -/
theorem rank_doubleLoopSpaceReducedHomology₀ (x : X) :
    Module.rank R ((reducedSingularHomologyFunctor (ModuleCat.of R R) 0).obj
      (TopCat.of (Ω (Ω X x) (Path.refl x)))) = Cardinal.mk {a : π_ 2 X x // a ≠ 1} := by
  rw [rank_reducedSingularHomologyFunctor_zero (Path.refl (Path.refl x))]
  exact Cardinal.mk_congr ((zerothHomotopyDoubleLoopSpaceEquiv x).subtypeEquiv fun c ↦ by
    rw [← zerothHomotopyDoubleLoopSpaceEquiv_mk_refl x,
      (zerothHomotopyDoubleLoopSpaceEquiv x).injective.ne_iff])

/-- *The dimension of the reduced zeroth homology of the double loop space.* Over a ring with the
strong rank condition, $`\tilde{H}_0(\Omega^2X; R)` has rank one less than the order of
$`\pi_2(X, x)` when this group is finite; when it is infinite, both sides are $`0`. -/
theorem finrank_doubleLoopSpaceReducedHomology₀ (x : X) :
    Module.finrank R ((reducedSingularHomologyFunctor (ModuleCat.of R R) 0).obj
      (TopCat.of (Ω (Ω X x) (Path.refl x)))) = Nat.card (π_ 2 X x) - 1 := by
  rw [finrank_reducedSingularHomologyFunctor_zero (Path.refl (Path.refl x)),
    Nat.card_congr (zerothHomotopyDoubleLoopSpaceEquiv x)]

namespace MooreLoopSpace

/-- *The rank of the reduced zeroth homology of the double Moore loop space* is the number of
nontrivial elements of $`\pi_2(X, x)`, over a ring with the strong rank condition. -/
theorem rank_doubleReducedHomology₀ (x : X) :
    Module.rank R ((reducedSingularHomologyFunctor (ModuleCat.of R R) 0).obj
      (TopCat.of (MooreLoopSpace (MooreLoopSpace X x) 1))) =
      Cardinal.mk {a : π_ 2 X x // a ≠ 1} := by
  rw [rank_reducedSingularHomologyFunctor_zero (1 : MooreLoopSpace (MooreLoopSpace X x) 1)]
  exact Cardinal.mk_congr ((zerothHomotopyDoubleEquiv x).subtypeEquiv fun c ↦ by
    rw [← zerothHomotopyDoubleEquiv_mk_one x, (zerothHomotopyDoubleEquiv x).injective.ne_iff])

/-- *The dimension of the reduced zeroth homology of the double Moore loop space.* Over a ring with
the strong rank condition, it has rank one less than the order of $`\pi_2(X, x)` when this group is
finite; when it is infinite, both sides are $`0`. -/
theorem finrank_doubleReducedHomology₀ (x : X) :
    Module.finrank R ((reducedSingularHomologyFunctor (ModuleCat.of R R) 0).obj
      (TopCat.of (MooreLoopSpace (MooreLoopSpace X x) 1))) = Nat.card (π_ 2 X x) - 1 := by
  rw [finrank_reducedSingularHomologyFunctor_zero (1 : MooreLoopSpace (MooreLoopSpace X x) 1),
    Nat.card_congr (zerothHomotopyDoubleEquiv x)]

end MooreLoopSpace

end Rank

end TauCeti
