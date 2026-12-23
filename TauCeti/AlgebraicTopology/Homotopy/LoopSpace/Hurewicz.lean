/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Comparison
public import TauCeti.Topology.PathSpace.Moore.Comparison.HomotopyGroup
import scripts.DocRoles

set_option doc.verso true

/-!
# Hurewicz isomorphisms for loop spaces

Let $`(X, x)` be a pointed space whose homotopy groups $`\pi_1, \ldots, \pi_{n+2}` at $`x` vanish.
Then the loop space $`\Omega X` is $`(n + 1)`-connected, since $`\pi_k(\Omega X) \cong \pi_{k+1}(X)`
in every degree $`k`, including $`k = 0`. The Hurewicz theorem for $`\Omega X` and the loop-space
shift therefore identify

$`H_{n+2}(\Omega X; \mathbb{Z}) \cong \pi_{n+3}(X, x)`.

Applying this to the loop space, if $`\pi_2, \ldots, \pi_{n+3}` vanish at $`x` (no condition on
$`\pi_1`), then

$`H_{n+2}(\Omega^2 X; \mathbb{Z}) \cong \pi_{n+4}(X, x)`,

so the first nonvanishing higher homotopy group $`\pi_k(X, x)`, $`k \ge 4`, is the homology of the
double loop space in degree $`k - 2`. The case $`k = 3` is degree-one Hurewicz
({name (scope := "TauCeti.AlgebraicTopology.Homotopy.LoopSpace.FirstHomology")}`TauCeti.MooreLoopSpace.doubleFirstHomologyAddEquiv`).
This is the homological input for detecting higher homotopy groups through double loop spaces.

Both the fixed-interval loop spaces $`\Omega X x` and the Moore loop spaces
{name}`TauCeti.MooreLoopSpace` of $`X` and $`x` are treated; for the latter the double-loop
identification is also stated for normalized cubical chains. The Hurewicz isomorphism used is the
cubical one ({name}`HomotopyGroup.cubicalHurewiczAddEquiv`), transported to simplicial singular
homology by the cubical–simplicial comparison.

## Main definitions

* {forward}`TauCeti.pathLoopSpaceHomologyAddEquiv`:
  $`\pi_{n+3}(X, x) \cong H_{n+2}(\Omega X; \mathbb{Z})`.
* {forward}`TauCeti.doubleLoopSpaceHomologyAddEquiv`:
  $`\pi_{n+4}(X, x) \cong H_{n+2}(\Omega^2 X; \mathbb{Z})`.
* {forward}`TauCeti.MooreLoopSpace.homologyAddEquiv` and
  {forward}`TauCeti.MooreLoopSpace.doubleHomologyAddEquiv`: the same for Moore loops.
* {forward}`TauCeti.MooreLoopSpace.doubleCubicalHomologyAddEquiv`: $`\pi_{n+4}(X, x)` is the
  normalized cubical homology $`H_{n+2}(\Omega^{M}\Omega^{M} X; \mathbb{Z})`.

## References

* A. Hatcher, _Algebraic Topology_, Theorem 4.32 and §4.1.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Propositions 5.11 and 6.21.
-/

public section

noncomputable section

open scoped Topology Topology.Homotopy
open AlgebraicTopology HomotopyGroup

namespace TauCeti

variable {X : Type} [TopologicalSpace X]

/-! ### Fixed-interval loops -/

/-- *Hurewicz for loop spaces.* If $`\pi_{k+1}(X, x)` vanishes for every $`k < n + 2`, then the
integral homology of the loop space {lean}`Ω X x` in degree $`n + 2` is
$`H_{n+2}(\Omega X; \mathbb{Z}) \cong \pi_{n+3}(X, x)`. -/
def pathLoopSpaceHomologyAddEquiv (x : X) (n : ℕ)
    (hX : ∀ k < n + 2, Subsingleton (π_ (k + 1) X x)) :
    Additive (π_ (n + 3) X x) ≃+ ((singularChains ℤ).obj (TopCat.of (Ω X x))).homology (n + 2) :=
  (pathLoopSpaceMulEquiv (n + 1)).symm.toAdditive.trans
    (cubicalHurewiczSingularHomologyAddEquiv fun k hk ↦
      (subsingleton_homotopyGroup_loopSpace_iff x k).mpr (hX k hk))

/-- {name}`TauCeti.pathLoopSpaceHomologyAddEquiv` is the inverse loop-space shift followed by the
Hurewicz isomorphism of the loop space. -/
theorem pathLoopSpaceHomologyAddEquiv_apply (x : X) (n : ℕ)
    (hX : ∀ k < n + 2, Subsingleton (π_ (k + 1) X x)) (a : Additive (π_ (n + 3) X x)) :
    pathLoopSpaceHomologyAddEquiv x n hX a =
      cubicalHurewiczSingularHomologyAddEquiv
        (fun k hk ↦ (subsingleton_homotopyGroup_loopSpace_iff x k).mpr (hX k hk))
        (Additive.ofMul ((pathLoopSpaceMulEquiv (n + 1)).symm a.toMul)) :=
  (rfl)

/-- *Hurewicz for double loop spaces.* If $`\pi_{k+2}(X, x)` vanishes for every $`k < n + 2`, then
the integral homology of the double loop space {lean}`Ω (Ω X x) (Path.refl x)` in degree $`n + 2` is
$`H_{n+2}(\Omega^2 X; \mathbb{Z}) \cong \pi_{n+4}(X, x)`. -/
def doubleLoopSpaceHomologyAddEquiv (x : X) (n : ℕ)
    (hX : ∀ k < n + 2, Subsingleton (π_ (k + 2) X x)) :
    Additive (π_ (n + 4) X x) ≃+
      ((singularChains ℤ).obj (TopCat.of (Ω (Ω X x) (Path.refl x)))).homology (n + 2) :=
  (pathLoopSpaceMulEquiv (n + 2)).symm.toAdditive.trans
    (pathLoopSpaceHomologyAddEquiv (Path.refl x) n fun k hk ↦
      (pathLoopSpaceMulEquiv (X := X) (x := x) k).toEquiv.subsingleton_congr.mpr (hX k hk))

/-- {name}`TauCeti.doubleLoopSpaceHomologyAddEquiv` is the inverse loop-space shift followed by the
Hurewicz identification for the loop space {lean}`Ω X x`. -/
theorem doubleLoopSpaceHomologyAddEquiv_apply (x : X) (n : ℕ)
    (hX : ∀ k < n + 2, Subsingleton (π_ (k + 2) X x)) (a : Additive (π_ (n + 4) X x)) :
    doubleLoopSpaceHomologyAddEquiv x n hX a =
      pathLoopSpaceHomologyAddEquiv (Path.refl x) n
        (fun k hk ↦
          (pathLoopSpaceMulEquiv (X := X) (x := x) k).toEquiv.subsingleton_congr.mpr (hX k hk))
        (Additive.ofMul ((pathLoopSpaceMulEquiv (n + 2)).symm a.toMul)) :=
  (rfl)

/-! ### Moore loops -/

namespace MooreLoopSpace

/-- *Hurewicz for Moore loop spaces.* If $`\pi_{k+1}(X, x)` vanishes for every $`k < n + 2`, then
the integral homology of the Moore loop space in degree $`n + 2` is
$`H_{n+2}(\Omega^{M} X; \mathbb{Z}) \cong \pi_{n+3}(X, x)`. -/
def homologyAddEquiv (x : X) (n : ℕ) (hX : ∀ k < n + 2, Subsingleton (π_ (k + 1) X x)) :
    Additive (π_ (n + 3) X x) ≃+
      ((singularChains ℤ).obj (TopCat.of (MooreLoopSpace X x))).homology (n + 2) :=
  (homotopyGroupMulEquiv x (n + 1)).symm.toAdditive.trans
    (cubicalHurewiczSingularHomologyAddEquiv fun k hk ↦
      (subsingleton_homotopyGroup_iff x k).mpr (hX k hk))

/-- {name}`TauCeti.MooreLoopSpace.homologyAddEquiv` is the inverse Moore loop-space shift followed
by the Hurewicz isomorphism of the Moore loop space. -/
theorem homologyAddEquiv_apply (x : X) (n : ℕ) (hX : ∀ k < n + 2, Subsingleton (π_ (k + 1) X x))
    (a : Additive (π_ (n + 3) X x)) :
    homologyAddEquiv x n hX a =
      cubicalHurewiczSingularHomologyAddEquiv
        (fun k hk ↦ (subsingleton_homotopyGroup_iff x k).mpr (hX k hk))
        (Additive.ofMul ((homotopyGroupMulEquiv x (n + 1)).symm a.toMul)) :=
  (rfl)

/-- *Hurewicz for double Moore loop spaces.* If $`\pi_{k+2}(X, x)` vanishes for every $`k < n + 2`,
then the integral homology of the double Moore loop space in degree $`n + 2` is
$`H_{n+2}(\Omega^{M}\Omega^{M} X; \mathbb{Z}) \cong \pi_{n+4}(X, x)`. -/
def doubleHomologyAddEquiv (x : X) (n : ℕ) (hX : ∀ k < n + 2, Subsingleton (π_ (k + 2) X x)) :
    Additive (π_ (n + 4) X x) ≃+
      ((singularChains ℤ).obj (TopCat.of (MooreLoopSpace (MooreLoopSpace X x) 1))).homology
        (n + 2) :=
  (homotopyGroupMulEquiv x (n + 2)).symm.toAdditive.trans
    (homologyAddEquiv (1 : MooreLoopSpace X x) n fun k hk ↦
      (homotopyGroupMulEquiv x k).toEquiv.subsingleton_congr.mpr (hX k hk))

/-- {name}`TauCeti.MooreLoopSpace.doubleHomologyAddEquiv` is the inverse Moore loop-space shift
followed by the Hurewicz identification for the Moore loop space. -/
theorem doubleHomologyAddEquiv_apply (x : X) (n : ℕ)
    (hX : ∀ k < n + 2, Subsingleton (π_ (k + 2) X x)) (a : Additive (π_ (n + 4) X x)) :
    doubleHomologyAddEquiv x n hX a =
      homologyAddEquiv (1 : MooreLoopSpace X x) n
        (fun k hk ↦ (homotopyGroupMulEquiv x k).toEquiv.subsingleton_congr.mpr (hX k hk))
        (Additive.ofMul ((homotopyGroupMulEquiv x (n + 2)).symm a.toMul)) :=
  (rfl)

/-- With normalized cubical chains: if $`\pi_{k+2}(X, x)` vanishes for every $`k < n + 2`, then
$`H_{n+2}(\Omega^{M}\Omega^{M} X; \mathbb{Z}) \cong \pi_{n+4}(X, x)`, through
{name}`TauCeti.singularCubicalHomologyIso`. -/
def doubleCubicalHomologyAddEquiv (x : X) (n : ℕ)
    (hX : ∀ k < n + 2, Subsingleton (π_ (k + 2) X x)) :
    Additive (π_ (n + 4) X x) ≃+
      ((normalizedCubicalChainComplex ℤ).obj
        (TopCat.of (MooreLoopSpace (MooreLoopSpace X x) 1))).homology (n + 2) :=
  let e := singularCubicalHomologyIso ℤ (TopCat.of (MooreLoopSpace (MooreLoopSpace X x) 1)) (n + 2)
  (doubleHomologyAddEquiv x n hX).trans e.toLinearEquiv.toAddEquiv

/-- The cubical identification is the singular one followed by the homology map of the named
singular-to-cubical comparison. -/
theorem doubleCubicalHomologyAddEquiv_apply (x : X) (n : ℕ)
    (hX : ∀ k < n + 2, Subsingleton (π_ (k + 2) X x)) (a : Additive (π_ (n + 4) X x)) :
    doubleCubicalHomologyAddEquiv x n hX a =
      (HomologicalComplex.homologyMap
        ((singularToCubical ℤ).app (TopCat.of (MooreLoopSpace (MooreLoopSpace X x) 1)))
          (n + 2)).hom (doubleHomologyAddEquiv x n hX a) := by
  simp only [doubleCubicalHomologyAddEquiv, AddEquiv.trans_apply]
  rw [← singularCubicalHomologyIso_hom]
  rfl

end MooreLoopSpace

end TauCeti
