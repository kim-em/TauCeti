/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.SphereMappingCone.Homology
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Absolute
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.PowerTorsion
public import TauCeti.AlgebraicTopology.Homotopy.ModTwoVanishing
import TauCeti.AlgebraicTopology.FundamentalGroup.Basic
import TauCeti.AlgebraicTopology.Homotopy.Relative.CellDimension
import scripts.DocRoles

set_option doc.verso true

/-!
# Homotopy groups of $`S^{n+1} \cup_f D^{n+2}` (Moore spaces)

Attaching an $`(n + 2)`-cell to the sphere $`S^{n+1}` along a map $`f : S^{n+1} \to S^{n+1}` gives
the space $`X = S^{n+1} \cup_f D^{n+2}` ({name}`TauCeti.sphereMappingCone` of $`f`), a CW complex
with one cell in each of the dimensions $`0`, $`n + 1` and $`n + 2`. When $`f` has degree $`m \ne 0`
it is the Moore space $`M(\mathbb{Z}/m, n + 1)`, whose homology is computed in
{module}`TauCeti.AlgebraicTopology.Cellular.SphereMappingCone.Homology`. This file computes its
homotopy groups up to degree $`n + 1`, and bounds the torsion of the higher ones.

* *Connectivity.* The $`n`-skeleton of $`X` is the point of its single $`0`-cell, so by cellular
  approximation (Hatcher, Corollary 4.12) every homotopy group $`\pi_k(X, x)` with $`k \le n` is
  trivial, at every base point ({forward}`TauCeti.subsingleton_homotopyGroup_sphereMappingCone`). In
  particular $`X` is path connected ({forward}`TauCeti.pathConnectedSpace_sphereMappingCone`), and
  simply connected for $`n \ge 1` ({forward}`TauCeti.simplyConnectedSpace_sphereMappingCone`).
* *The homotopy group in degree $`n + 1`.* For $`n \ge 1` the Hurewicz theorem identifies
  $`\pi_{n+1}(X)` with $`H_{n+1}(X; \mathbb{Z}) \cong \mathbb{Z}/m`. Writing the sphere as
  $`S^{n+2}`, for $`f : S^{n+2} \to S^{n+2}` of integral degree $`m`, this is
  $`\pi_{n+2}(S^{n+2} \cup_f D^{n+3}) \cong \mathbb{Z}/m`
  ({forward}`TauCeti.sphereMappingConeHomotopyGroupAddEquiv`).
* *Power torsion.* For $`n \ge 1`, $`X` is simply connected and its positive-degree integral
  homology is killed by $`m`, so by Serre's Hurewicz theorem modulo a class every homotopy group of
  $`X` is annihilated by a power of $`m`
  ({forward}`TauCeti.isKilledBySomePower_homotopyGroup_sphereMappingCone`). For $`m \ne 0` these are
  torsion groups ({forward}`TauCeti.isMulTorsion_homotopyGroup_sphereMappingCone`).
* *Mod-two vanishing.* If the degree of $`f` with coefficients in $`\mathbb{F}_2` is odd, then $`X`
  has the mod-two homology of a point, and for $`n \ge 1` it is simply connected, so Serre's mod-two
  vanishing theorem
  ({name}`TauCeti.isUniquelyTwoDivisible_homotopyGroup_of_subsingleton_singularHomology`) makes
  every higher homotopy group of $`X` uniquely two-divisible
  ({forward}`TauCeti.isUniquelyTwoDivisible_homotopyGroup_sphereMappingCone`).

For the Moore space $`M(\mathbb{Z}/3, 2) = S^2 \cup_f D^3`, with $`f` of degree $`3`, this says that
$`M(\mathbb{Z}/3, 2)` is simply connected, that $`\pi_2(M(\mathbb{Z}/3, 2)) \cong \mathbb{Z}/3`, and
that every $`\pi_i(M(\mathbb{Z}/3, 2))`, $`i \ge 2`, is uniquely two-divisible, although
$`M(\mathbb{Z}/3, 2)` does not have the integral homology of a point. The sphere $`S^2` itself, with
$`\pi_2(S^2) \cong \mathbb{Z}`, shows that the hypothesis on mod-two homology cannot be dropped
({name}`TauCeti.not_isUniquelyTwoDivisible_homotopyGroup_sphere`).

## Main results

* {forward}`TauCeti.subsingleton_homotopyGroup_sphereMappingCone`:
  $`\pi_k(S^{n+1} \cup_f D^{n+2}, x)` is trivial for $`k \le n`.
* {forward}`TauCeti.pathConnectedSpace_sphereMappingCone`,
  {forward}`TauCeti.simplyConnectedSpace_sphereMappingCone`: the space is path connected, and simply
  connected for $`n \ge 1`.
* {forward}`TauCeti.sphereMappingConeHomotopyGroupAddEquiv`:
  $`\pi_{n+2}(S^{n+2} \cup_f D^{n+3}) \cong \mathbb{Z}/m` for $`f` of degree $`m`.
* {forward}`TauCeti.isKilledBySomePower_homotopyGroup_sphereMappingCone`,
  {forward}`TauCeti.isMulTorsion_homotopyGroup_sphereMappingCone`: for $`f` of degree $`m`, the
  higher homotopy groups of $`S^{n+2} \cup_f D^{n+3}` are annihilated by powers of $`m`, so they are
  torsion groups for $`m \ne 0`.
* {forward}`TauCeti.isUniquelyTwoDivisible_homotopyGroup_sphereMappingCone`: for $`f` of odd degree
  mod two, the higher homotopy groups of $`S^{n+2} \cup_f D^{n+3}` are uniquely two-divisible.

## References

* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 4.1, Corollary 4.12, and Section 4.2, Theorem 4.32 (the Hurewicz theorem).
* J.-P. Serre, _Groupes d'homotopie et classes de groupes abéliens_, Ann. of Math. 58 (1953),
  258–294, Chapter III, Theorem 1.
-/

public section

noncomputable section

open CategoryTheory Limits Metric Set Topology Topology.RelCWComplex

open scoped Topology.Homotopy

universe u

namespace TauCeti

/-! ### Connectivity -/

section Connectivity

variable {ι : Type u} [Fintype ι] {n : ℕ} (h : Fintype.card ι = n + 1 + 1)
  (f : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + 1))) 1, sphere (0 : EuclideanSpace ℝ ι) 1))

include h in
/-- *The mapping cone $`S^{n+1} \cup_f D^{n+2}` is {lean}`n`-connected.* For every map
$`f : S^{n+1} \to S^{n+1}`, the homotopy group $`\pi_k(S^{n+1} \cup_f D^{n+2}, x)` is trivial for
$`k \le n`, at every base point {lean}`x`: the CW complex $`S^{n+1} \cup_f D^{n+2}` has a single
$`0`-cell and no cells in the dimensions $`1, \ldots, n`
({name}`TauCeti.subsingleton_homotopyGroup_of_isEmpty_cell`). -/
theorem subsingleton_homotopyGroup_sphereMappingCone {k : ℕ} (hk : k ≤ n)
    (x : sphereMappingCone f) : Subsingleton (π_ k (sphereMappingCone f) x) :=
  letI := sphereMappingConeCWComplex h le_rfl f
  letI := uniqueCellZeroSphereMappingConeCWComplex h le_rfl f n.succ_ne_zero
  subsingleton_homotopyGroup_of_isEmpty_cell (n := n)
    (fun _ hm hmn ↦
      isEmpty_cell_sphereMappingConeCWComplex h le_rfl f (by omega) (by omega) (by omega))
    (by simpa using hk) x

include h in
/-- *The mapping cone $`S^{n+1} \cup_f D^{n+2}` is path connected*, for every {lean}`n` and every
map {lean}`f`: it has a single $`0`-cell. -/
theorem pathConnectedSpace_sphereMappingCone : PathConnectedSpace (sphereMappingCone f) :=
  letI := sphereMappingConeCWComplex h le_rfl f
  letI := uniqueCellZeroSphereMappingConeCWComplex h le_rfl f n.succ_ne_zero
  pathConnectedSpace_of_unique_cell_zero _

include h in
/-- *The mapping cone $`S^{n+1} \cup_f D^{n+2}` is simply connected for $`n \ge 1`*, for every map
{lean}`f`.
-/
theorem simplyConnectedSpace_sphereMappingCone (hn : n ≠ 0) :
    SimplyConnectedSpace (sphereMappingCone f) := by
  have := pathConnectedSpace_sphereMappingCone h f
  let x : sphereMappingCone f := Classical.arbitrary _
  have := subsingleton_homotopyGroup_sphereMappingCone h f (Nat.one_le_iff_ne_zero.2 hn) x
  have : Subsingleton (FundamentalGroup (sphereMappingCone f) x) :=
    HomotopyGroup.pi1MulEquivFundamentalGroup.symm.toEquiv.subsingleton
  exact simplyConnectedSpace_of_subsingleton_fundamentalGroup x

end Connectivity

/-! ### The homotopy group $`\pi_{n+2}(S^{n+2} \cup_f D^{n+3})` -/

section Hurewicz

variable {ι : Type} [Fintype ι] {n : ℕ} (h : Fintype.card ι = n + 1 + 1 + 1)
  (f : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + 1 + 1))) 1,
    sphere (0 : EuclideanSpace ℝ ι) 1))
  (b : OrthonormalBasis (Fin (n + 1 + 1 + 1)) ℝ (EuclideanSpace ℝ ι)) {m : ℤ}
  (hf : (reducedSingularHomologyTopCatSphereIso (ModuleCat.of ℤ ℤ) (n + 1 + 1)).inv ≫
      (reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) (n + 1 + 1)).map
        (TopCat.ofHom (f.comp ⟨ULift.down, continuous_uliftDown⟩)) =
    m • (reducedSingularHomologySphereIso (ModuleCat.of ℤ ℤ) b).inv)

include h in
/-- *$`\pi_{n+2}(S^{n+2} \cup_f D^{n+3}) \cong \mathbb{Z}/m`.* For $`f : S^{n+2} \to S^{n+2}` of
degree {lean}`m`, in the sense that {lean}`f` sends the standard generator of
$`H^{\mathrm{red}}_{n+2}(S^{n+2}; \mathbb{Z})` to {lean}`m` times the generator determined by the
orthonormal basis {lean}`b`, $`\pi_{n+2}(S^{n+2} \cup_f D^{n+3}, x) \cong \mathbb{Z}/m` at every
base point {lean}`x`. It is the Hurewicz isomorphism ({name}`HomotopyGroup.hurewiczAddEquiv`) of the
$`(n + 1)`-connected space $`S^{n+2} \cup_f D^{n+3}`, followed by
$`H_{n+2}(S^{n+2} \cup_f D^{n+3}; \mathbb{Z}) \cong \mathbb{Z}/m`
({name}`TauCeti.sphereMappingConeSingularHomologyIntLinearEquiv`). For $`|m| \ge 2` this is the
first nontrivial homotopy group of the Moore space $`M(\mathbb{Z}/m, n + 2)`. -/
def sphereMappingConeHomotopyGroupAddEquiv (x : sphereMappingCone f) :
    Additive (π_ (n + 2) (sphereMappingCone f) x) ≃+ ZMod m.natAbs :=
  (HomotopyGroup.hurewiczAddEquiv fun _ hk ↦
    subsingleton_homotopyGroup_sphereMappingCone h f (by omega) x).trans
    (sphereMappingConeSingularHomologyIntLinearEquiv h f b hf).toAddEquiv

/-- The isomorphism $`\pi_{n+2}(S^{n+2} \cup_f D^{n+3}) \cong \mathbb{Z}/m` reads the image of a
homotopy class under the integral Hurewicz homomorphism in
$`H_{n+2}(S^{n+2} \cup_f D^{n+3}; \mathbb{Z}) \cong \mathbb{Z}/m`. -/
@[simp]
theorem sphereMappingConeHomotopyGroupAddEquiv_apply (x : sphereMappingCone f)
    (a : Additive (π_ (n + 2) (sphereMappingCone f) x)) :
    sphereMappingConeHomotopyGroupAddEquiv h f b hf x a =
      sphereMappingConeSingularHomologyIntLinearEquiv h f b hf
        ((HomotopyGroup.hurewiczHom (ModuleCat.of ℤ ℤ) (n + 1) a).hom 1) := by
  rw [sphereMappingConeHomotopyGroupAddEquiv, AddEquiv.trans_apply,
    HomotopyGroup.hurewiczAddEquiv_apply]
  rfl

include h hf in
/-- *The homotopy groups of $`S^{n+2} \cup_f D^{n+3}` are annihilated by powers of the degree.* For
$`f : S^{n+2} \to S^{n+2}` of degree {lean}`m`, every homotopy group
$`\pi_{j+2}(S^{n+2} \cup_f D^{n+3}, x)` is annihilated by some power of {lean}`m`. The space is
simply connected and its positive-degree integral homology is killed by {lean}`m`
({name}`TauCeti.zsmul_eq_zero_sphereMappingCone_singularHomology`), so this is Serre's Hurewicz
theorem modulo the groups annihilated by a power of {lean}`m`
({name}`TauCeti.isKilledBySomePower_homotopyGroup_of_isKilledBySomePower_singularHomology`). -/
theorem isKilledBySomePower_homotopyGroup_sphereMappingCone (x : sphereMappingCone f) (j : ℕ) :
    AddCommGrpCat.isKilledBySomePower m.natAbs
      (AddCommGrpCat.of (Additive (π_ (j + 2) (sphereMappingCone f) x))) := by
  have := simplyConnectedSpace_sphereMappingCone h f n.succ_ne_zero
  refine isKilledBySomePower_homotopyGroup_of_isKilledBySomePower_singularHomology (k := j + 2)
    (fun i hi _ ↦ (AddCommGrpCat.prop_inverseImage_isKilledBySomePower_iff _ _).2 ⟨1, ?_⟩) x le_rfl
  rw [← singularHomologyFunctor_obj_obj]
  intro z
  -- `|m|` is a multiple of `m`, which kills `z`.
  obtain ⟨c, hc⟩ := Int.dvd_natAbs.2 (dvd_refl m)
  rw [pow_one, hc, mul_comm, mul_smul,
    zsmul_eq_zero_sphereMappingCone_singularHomology h ℤ f b hf hi z, zsmul_zero]

include h hf in
/-- *The homotopy groups of the Moore space $`M(\mathbb{Z}/m, n + 2)` are torsion groups.* For
$`f : S^{n+2} \to S^{n+2}` of degree $`m \ne 0`, every homotopy group
$`\pi_{j+2}(S^{n+2} \cup_f D^{n+3}, x)` is a torsion group, annihilated by a power of {lean}`m`
({name}`TauCeti.isKilledBySomePower_homotopyGroup_sphereMappingCone`). For $`m = 0` the space has
the homology of $`S^{n+2} \lor S^{n+3}`, and $`\pi_{n+2} \cong \mathbb{Z}` is not torsion. -/
theorem isMulTorsion_homotopyGroup_sphereMappingCone (hm : m ≠ 0) (x : sphereMappingCone f)
    (j : ℕ) : IsMulTorsion (π_ (j + 2) (sphereMappingCone f) x) :=
  fun a ↦ isOfFinAddOrder_ofMul_iff.1 ((AddCommGrpCat.prop_isTorsion_iff _).1
    (AddCommGrpCat.isKilledBySomePower_le_isTorsion (Int.natAbs_ne_zero.2 hm) _
      (isKilledBySomePower_homotopyGroup_sphereMappingCone h f b hf x j)) (Additive.ofMul a))

end Hurewicz

/-! ### Mod-two vanishing -/

section ModTwo

variable {ι : Type u} [Fintype ι] {n : ℕ} (h : Fintype.card ι = n + 1 + 1 + 1)
  {k : Type u} [CommRing k] (e : k ≃+* ZMod 2)
  (f : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + 1 + 1))) 1,
    sphere (0 : EuclideanSpace ℝ ι) 1))
  (b : OrthonormalBasis (Fin (n + 1 + 1 + 1)) ℝ (EuclideanSpace ℝ ι)) {m : ℤ}
  (hf : (reducedSingularHomologyTopCatSphereIso (ModuleCat.of k k) (n + 1 + 1)).inv ≫
      (reducedSingularHomologyFunctor (ModuleCat.of k k) (n + 1 + 1)).map
        (TopCat.ofHom (f.comp ⟨ULift.down, continuous_uliftDown⟩)) =
    m • (reducedSingularHomologySphereIso (ModuleCat.of k k) b).inv)

include h e hf in
/-- *The higher homotopy groups of $`S^{n+2} \cup_f D^{n+3}` are uniquely two-divisible for
{lean}`f` of odd degree.* Let $`f : S^{n+2} \to S^{n+2}` have odd degree {lean}`m` with coefficients
in a ring {lean}`k ≃+* ZMod 2`. Then $`S^{n+2} \cup_f D^{n+3}` is simply connected and has the
mod-two homology of a point, so by Serre's mod-two vanishing theorem every homotopy group
$`\pi_{j+2}(S^{n+2} \cup_f D^{n+3}, x)` is uniquely two-divisible. For $`n = 0` and {lean}`f` of
degree $`3` this is the Moore space $`M(\mathbb{Z}/3, 2)`. -/
theorem isUniquelyTwoDivisible_homotopyGroup_sphereMappingCone (hm : Odd m)
    (x : sphereMappingCone f) (j : ℕ) :
    IsUniquelyTwoDivisible (Additive (π_ (j + 2) (sphereMappingCone f) x)) := by
  have := simplyConnectedSpace_sphereMappingCone h f n.succ_ne_zero
  -- The degree is `1` in `k`, a unit, so the mod-two homology vanishes in positive degrees.
  have hunit : IsUnit (m : k) := by
    rw [← map_intCast e.symm, hm.intCast_zmod_two, map_one]
    exact isUnit_one
  exact isUniquelyTwoDivisible_homotopyGroup_of_subsingleton_singularHomology e
    (fun i ↦ ModuleCat.isZero_iff_subsingleton.1
      (isZero_sphereMappingCone_singularHomology_of_isUnit h k f b hf hunit i.succ_ne_zero))
    x j

end ModTwo

end TauCeti
