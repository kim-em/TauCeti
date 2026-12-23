/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.EilenbergMacLane.PowerTorsion
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Comparison
public import TauCeti.AlgebraicTopology.Homotopy.NConnectedCover
import TauCeti.AlgebraicTopology.Homotopy.WhiteheadTower
import TauCeti.AlgebraicTopology.Singular.Homotopy.WeakHomotopyEquivalence
import TauCeti.CategoryTheory.Abelian.SerreClass.MorphismProperty
import scripts.DocRoles

set_option doc.verso true

/-!
# The Hurewicz theorem modulo the groups annihilated by a power of $`d`

*Theorem* (Serre). Let $`d` be a natural number, $`Y` a simply connected space and $`k` a natural
number such that every integral homology group $`H_i(Y; \mathbb{Z})`, $`1 \le i \le k`, is
annihilated by some power of $`d`. Then so is every homotopy group $`\pi_i(Y)`, $`2 \le i \le k`
({forward}`TauCeti.isKilledBySomePower_homotopyGroup_of_isKilledBySomePower_singularHomology`). No
finite generation and no CW structure is assumed.

This is the vanishing half of Serre's Hurewicz theorem modulo a class of abelian groups, for the
Serre class {forward_lean}`AddCommGrpCat.isKilledBySomePower d` of groups annihilated by _some_
power of $`d`. The groups annihilated by one fixed power $`d^m`, $`d \ge 2`, $`m \ge 1`, do not form
a Serre class, and the class is not the class of groups each of whose elements is annihilated by
some power of $`d`: $`\bigoplus_m \mathbb{Z}/d^m` lies in the second and not in the first. For
finitely generated groups the two agree.

The proof climbs the Whitehead tower one homotopy group at a time, as for mod-two vanishing.

* *First homotopy group.* If $`Z` is $`(n - 1)`-connected, $`n \ge 2`, the Hurewicz isomorphism
  $`\pi_n(Z) \cong H_n(Z; \mathbb{Z})` puts $`\pi_n(Z)` in the class as soon as
  $`H_n(Z; \mathbb{Z})` is.
* *One step up the tower.* The projection $`Z\langle n\rangle \to Z` of the $`n`-connected cover is
  a fibration whose fibres are homotopy equivalent to the loop space of a $`K(\pi_n(Z), n)`, a
  $`K(\pi_n(Z), n - 1)` ({name}`TauCeti.nConnectedCoverFiberHomotopyEquivLoopSpace`). Its homology
  in positive degrees is in the class
  ({name}`TauCeti.IsEilenbergMacLaneSpace.isKilledBySomePower_singularHomology`), and in the
  finitely many degrees up to $`k` it is annihilated by one common power of $`d`. The comparison
  theorem modulo a Serre class
  ({name}`TauCeti.TopCat.isoModSerre_singularHomologyMap_of_prop_fiber`) then makes the projection
  an isomorphism on $`H_i(-; \mathbb{Z})` modulo the class for $`i \le k`, so
  $`H_i(Z\langle n\rangle; \mathbb{Z})` is in the class for $`1 \le i \le k`
  ({forward}`TauCeti.isKilledBySomePower_singularHomology_nConnectedCover`).
* *The induction.* The cover $`Z\langle n\rangle` is $`n`-connected and has the homotopy groups of
  $`Z` above $`n`, so the first step applies to it in degree $`n + 1`. This is the shared induction
  along the Whitehead tower, {name}`TauCeti.whiteheadTower_induction`.

## Main results

* {forward}`TauCeti.isKilledBySomePower_singularHomology_nConnectedCover`: the $`n`-connected cover
  of an $`(n - 1)`-connected Hausdorff space whose homology in degrees $`1, \ldots, k`,
  $`2 \le n \le k`, is annihilated by powers of $`d` has the same property.
* {forward}`TauCeti.isKilledBySomePower_homotopyGroup_of_isKilledBySomePower_singularHomology`: the
  homotopy groups $`\pi_i(Y)`, $`2 \le i \le k`, of a simply connected space whose homology in
  degrees $`1, \ldots, k` is annihilated by powers of $`d` are annihilated by powers of $`d`.

## References

* J.-P. Serre, _Groupes d'homotopie et classes de groupes abéliens_, Ann. of Math. 58 (1953),
  258–294, Theorem 1 (the Hurewicz theorem modulo a class).
* A. Hatcher, _Algebraic Topology_, Cambridge University Press, 2002, Sections 4.1–4.3.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology

open scoped Topology Topology.Homotopy

namespace TauCeti

variable {d : ℕ}

/-- The first possible homotopy group: the homotopy group $`\pi_{n+2}` of an $`(n + 1)`-connected
space whose homology $`H_{n+2}(-; \mathbb{Z})` is annihilated by some power of {lean}`d` is
annihilated by some power of {lean}`d`, by the Hurewicz theorem. -/
private theorem isKilledBySomePower_homotopyGroup_of_connected {Z : Type} [TopologicalSpace Z]
    [PathConnectedSpace Z] {z : Z} {n : ℕ}
    (hZ : ∀ q, q ≠ 0 → q < n + 2 → Subsingleton (π_ q Z z))
    (h : AddCommGrpCat.isKilledBySomePower d
      (AddCommGrpCat.of (((singularChains ℤ).obj (TopCat.of Z)).homology (n + 2)))) :
    AddCommGrpCat.isKilledBySomePower d (AddCommGrpCat.of (Additive (π_ (n + 2) Z z))) := by
  refine (AddCommGrpCat.isKilledBySomePower d).prop_of_iso
    (HomotopyGroup.cubicalHurewiczSingularHomologyAddEquiv fun q hq ↦ ?_).symm.toAddCommGrpIso h
  rcases eq_or_ne q 0 with rfl | hq0
  · exact (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero z).1 inferInstance
  · exact hZ q hq0 hq

/-- *The $`n`-connected cover, modulo the groups annihilated by a power of {lean}`d`.* Let {lean}`X`
be a Hausdorff, path-connected space whose homotopy groups $`\pi_q` vanish for $`1 \le q < m + 2`,
and whose integral homology $`H_q(X; \mathbb{Z})` is annihilated by some power of {lean}`d` for
$`1 \le q \le k`, where $`m + 2 \le k`. Then the integral homology of its $`(m + 2)`-connected cover
$`X\langle m + 2\rangle` is annihilated by some power of {lean}`d` in the same degrees. -/
theorem isKilledBySomePower_singularHomology_nConnectedCover (X : TopCat.{0}) [T2Space X]
    [PathConnectedSpace X] (x : X) (m : ℕ) {k : ℕ} (hmk : m + 2 ≤ k)
    (hX : ∀ q, q ≠ 0 → q < m + 2 → Subsingleton (π_ q X x))
    (hXd : ∀ q, q ≠ 0 → q ≤ k → AddCommGrpCat.isKilledBySomePower d
      (AddCommGrpCat.of (((singularChains ℤ).obj X).homology q)))
    {q : ℕ} (hq0 : q ≠ 0) (hq : q ≤ k) :
    AddCommGrpCat.isKilledBySomePower d
      (AddCommGrpCat.of (((singularChains ℤ).obj (nConnectedCover (m + 2) X x)).homology q)) := by
  -- `πₘ₊₂(X)` is annihilated by a power of `d`, by the Hurewicz theorem.
  have hπ := isKilledBySomePower_homotopyGroup_of_connected (Z := X) (z := x) (n := m) hX
    (hXd (m + 2) (by omega) hmk)
  -- The Postnikov section `K` of `X` is a `K(πₘ₊₂(X), m + 2)`, so its loop space is a
  -- `K(πₘ₊₂(X), m + 1)`, and one power `d ^ M` annihilates the homology of every fibre of the
  -- cover in degrees `1, …, k`.
  have hK := (isEilenbergMacLaneSpace_killHomotopyGroups (m + 2) X x hX).of_mulEquiv
    (MulEquiv.multiplicativeAdditive _).symm
  have := hK.pathConnectedSpace
  obtain ⟨M, hM⟩ := exists_isKilledBy_singularHomology_of_homotopyEquiv
    (Y := fun b ↦ (nConnectedCoverProj (m + 2) X x).fiber b) (k := k)
    (fun b ↦ nConnectedCoverFiberHomotopyEquivLoopSpace (m + 2) X x b
      (PathConnectedSpace.somePath _ _))
    fun q hq0 _ ↦ by
      obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq0
      exact IsEilenbergMacLaneSpace.isKilledBySomePower_singularHomology hπ hK.loopSpace q
  -- So the projection is an isomorphism modulo the class on `H_q(-; ℤ)`.
  let P := (AddCommGrpCat.isKilledBySomePower d).inverseImage
    (forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat)
  have hiso := TauCeti.TopCat.isoModSerre_singularHomologyMap_of_prop_fiber P
    (ObjectProperty.isKilledBy (ModuleCat.{0} ℤ) (d ^ M))
    (AddCommGrpCat.isKilledBy_pow_le_inverseImage_isKilledBySomePower d M)
    (serreFibrations_nConnectedCoverProj (m + 2) X x) q
    (fun b ↦ (isEilenbergMacLaneSpace_fiber_nConnectedCoverProj X x m hX b).choose_spec
      |>.pathConnectedSpace)
    fun b j hj0 hj ↦ hM b j hj0 (hj.trans hq)
  exact P.prop_of_monoModSerre hiso.1 (hXd q hq0 hq)

/-- *The Hurewicz theorem modulo the groups annihilated by a power of {lean}`d`* (Serre). Let
{lean}`Y` be a simply connected space whose integral homology $`H_i(Y; \mathbb{Z})` is annihilated
by some power of {lean}`d` for every $`1 \le i \le k`. Then every homotopy group $`\pi_i(Y)`,
$`2 \le i \le k`, is annihilated by some power of {lean}`d`. No finite generation or CW structure is
assumed. -/
theorem isKilledBySomePower_homotopyGroup_of_isKilledBySomePower_singularHomology {Y : Type}
    [TopologicalSpace Y] [SimplyConnectedSpace Y] {k : ℕ}
    (hY : ∀ i, i ≠ 0 → i ≤ k → AddCommGrpCat.isKilledBySomePower d
      (AddCommGrpCat.of (((singularChains ℤ).obj (TopCat.of Y)).homology i)))
    (y : Y) {n : ℕ} (hn : n + 2 ≤ k) :
    AddCommGrpCat.isKilledBySomePower d (AddCommGrpCat.of (Additive (π_ (n + 2) Y y))) := by
  -- `Y` is `1`-connected: its fundamental group is trivial.
  have h₁ (q : ℕ) (hq0 : q ≠ 0) (hq : q < 2) : Subsingleton (π_ q Y y) := by
    obtain rfl : q = 1 := by omega
    exact HomotopyGroup.pi1MulEquivFundamentalGroup.toEquiv.subsingleton
  refine whiteheadTower_induction (N := n)
    (fun X ↦ ∀ q, q ≠ 0 → q ≤ k → AddCommGrpCat.isKilledBySomePower d
      (AddCommGrpCat.of (((singularChains ℤ).obj X).homology q)))
    (fun G _ ↦ AddCommGrpCat.isKilledBySomePower d (AddCommGrpCat.of (Additive G)))
    (fun _ _ f hf hd q hq0 hq ↦ ?_)
    (fun _ _ _ _ e ↦
      (AddCommGrpCat.isKilledBySomePower d).prop_of_iso e.toAdditive.toAddCommGrpIso)
    (fun _ hZ hZd ↦ isKilledBySomePower_homotopyGroup_of_connected hZ (hZd _ (by omega) hn))
    (fun m _ X _ _ x hX hXd _ hq0 hq ↦
      isKilledBySomePower_singularHomology_nConnectedCover X x m (by omega) hX hXd hq0 hq)
    (Nat.zero_le n) y h₁ hY
  -- A weak homotopy equivalence is a homology isomorphism.
  exact ((AddCommGrpCat.isKilledBySomePower d).inverseImage
    (forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat)).prop_of_iso
    (@asIso _ _ _ _ _ (hf.isIso_singularHomologyMap (ModuleCat.of ℤ ℤ) q)).symm (hd q hq0 hq)

end TauCeti
