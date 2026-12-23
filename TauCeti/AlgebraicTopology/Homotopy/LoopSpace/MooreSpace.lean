/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.SphereMappingCone.HomotopyGroup
public import TauCeti.AlgebraicTopology.Homotopy.LoopSpace.NonTorsionKernel
import scripts.DocRoles

set_option doc.verso true

/-!
# The degrees detected by the homotopy groups of a Moore space

Barraud, Damian, Humilière and Oancea find closed characteristics on the cotangent bundle of a
closed manifold $`Q` around the image of a map $`S \to T\cdot Q` of degree $`d` when the homotopy
groups of $`Q` _detect_ $`d` ({name}`TauCeti.HomotopyGroupsDetectDegree`): $`d \ne 0` and
$`\pi_2(Q)` is nontrivial, or the first nontrivial group $`\pi_{k+3}(Q)` above $`\pi_2` has an
element $`a` with $`a^d \ne 1`, or some $`\pi_{\mathcal{l}+3}(Q)` is annihilated by no power of
$`d`. This file decides the condition on the Moore spaces $`X = S^{n+3} \cup_f D^{n+4}`, $`f` of
degree $`m`, whose first nontrivial homotopy group is $`\pi_{n+3}(X) \cong \mathbb{Z}/m`
({name}`TauCeti.sphereMappingConeHomotopyGroupAddEquiv`):

$`X` detects $`d` exactly when $`m` does not divide $`d`

({forward}`TauCeti.homotopyGroupsDetectDegree_sphereMappingCone_iff`).

If $`m \nmid d`, the generator $`a` of $`\pi_{n+3}(X) \cong \mathbb{Z}/m` has $`a^d \ne 1`, and the
groups below it are trivial. Conversely, let $`m \mid d`. Then $`\pi_2(X)` is trivial and every
element of $`\pi_{n+3}(X)` has $`a^d = 1`. Every higher homotopy group of $`X` is annihilated by a
power of $`m`, by Serre's Hurewicz theorem modulo a class
({name}`TauCeti.isKilledBySomePower_homotopyGroup_sphereMappingCone`), hence by a power of $`d`,
which excludes the third alternative. The second alternative at a group above $`\pi_{n+3}(X)` would
need $`\pi_{n+3}(X) \cong \mathbb{Z}/m` to be trivial, so $`m = \pm1`, and then every homotopy group
of $`X` is trivial.

For $`d = 2`, the Moore space $`M(\mathbb{Z}/3, 3)` detects $`d` although each of its homotopy
groups is a torsion group ({name}`TauCeti.isMulTorsion_homotopyGroup_sphereMappingCone`), while
$`M(\mathbb{Z}/2, 3)` does not detect $`d`.

## Main results

* {forward}`TauCeti.homotopyGroupsDetectDegree_sphereMappingCone_iff`: the Moore space
  $`S^{n+3} \cup_f D^{n+4}`, $`f` of degree $`m`, detects $`d` exactly when $`m \nmid d`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Proposition 5.11 and Theorem 5.10.
* J.-P. Serre, _Groupes d'homotopie et classes de groupes abéliens_, Ann. of Math. 58 (1953),
  258–294, Chapter III.
-/

public section

noncomputable section

open CategoryTheory AlgebraicTopology Metric

open scoped Topology

namespace TauCeti

variable {ι : Type} [Fintype ι] {n : ℕ} (h : Fintype.card ι = n + 1 + 1 + 1 + 1)
  (f : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + 1 + 1 + 1))) 1,
    sphere (0 : EuclideanSpace ℝ ι) 1))
  (b : OrthonormalBasis (Fin (n + 1 + 1 + 1 + 1)) ℝ (EuclideanSpace ℝ ι)) {m : ℤ}
  (hf : (reducedSingularHomologyTopCatSphereIso (ModuleCat.of ℤ ℤ) (n + 1 + 1 + 1)).inv ≫
      (reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) (n + 1 + 1 + 1)).map
        (TopCat.ofHom (f.comp ⟨ULift.down, continuous_uliftDown⟩)) =
    m • (reducedSingularHomologySphereIso (ModuleCat.of ℤ ℤ) b).inv)

include h hf in
/-- In $`\pi_{n+3}(S^{n+3} \cup_f D^{n+4}) \cong \mathbb{Z}/m`, every element satisfies $`a^d = 1`
exactly when $`m \mid d`.
-/
private theorem forall_zpow_eq_one_iff_dvd (x : sphereMappingCone f) {d : ℤ} :
    (∀ a : π_ (n + 3) (sphereMappingCone f) x, a ^ d = 1) ↔ m ∣ d := by
  let e := sphereMappingConeHomotopyGroupAddEquiv (n := n + 1) h f b hf x
  -- Through `e`, the `d`-th power is multiplication by `d` in `ℤ/m`.
  have key (a : π_ (n + 3) (sphereMappingCone f) x) :
      a ^ d = 1 ↔ (d : ZMod m.natAbs) * e (Additive.ofMul a) = 0 := by
    simp [← zsmul_eq_mul, ← map_zsmul, ← ofMul_zpow]
  refine ⟨fun H ↦ ?_, fun hmd a ↦ ?_⟩
  · have := (key (Additive.toMul (e.symm 1))).1 (H _)
    rw [ofMul_toMul, AddEquiv.apply_symm_apply, mul_one] at this
    exact Int.natAbs_dvd.1 ((ZMod.intCast_zmod_eq_zero_iff_dvd d m.natAbs).1 this)
  · rw [key, (ZMod.intCast_zmod_eq_zero_iff_dvd d m.natAbs).2 (Int.natAbs_dvd.2 hmd), zero_mul]

include h hf in
/-- *The degrees detected by a Moore space.* Let $`f : S^{n+3} \to S^{n+3}` have degree {lean}`m`,
so that $`S^{n+3} \cup_f D^{n+4}` is the Moore space $`M(\mathbb{Z}/m, n + 3)` for $`m \ne 0`. Its
homotopy groups detect the integer {lean}`d`, in the sense of the alternatives of Proposition 5.11
of Barraud–Damian–Humilière–Oancea, exactly when {lean}`m` does not divide {lean}`d`. -/
theorem homotopyGroupsDetectDegree_sphereMappingCone_iff (x : sphereMappingCone f) {d : ℤ} :
    HomotopyGroupsDetectDegree (sphereMappingCone f) x d ↔ ¬ m ∣ d := by
  have hconn (j : ℕ) (hj : j ≤ n + 2) : Subsingleton (π_ j (sphereMappingCone f) x) :=
    subsingleton_homotopyGroup_sphereMappingCone (n := n + 1 + 1) h f hj x
  refine ⟨fun hX hmd ↦ ?_, fun hmd ↦ ?_⟩
  · rcases homotopyGroupsDetectDegree_iff.1 hX with ⟨-, h2⟩ | ⟨k, hk, a, ha⟩ | ⟨ℓ, hℓ⟩
    · -- `π₂` is trivial.
      have := hconn 2 (by omega)
      exact false_of_nontrivial_of_subsingleton (π_ 2 (sphereMappingCone f) x)
    · rcases lt_trichotomy k n with hkn | rfl | hkn
      · -- Below `π_{n+3}` the homotopy groups are trivial.
        have := hconn (k + 3) (by omega)
        exact ha (Subsingleton.elim _ _)
      · exact ha ((forall_zpow_eq_one_iff_dvd h f b hf x).2 hmd a)
      · -- If `π_{n+3} ≅ ℤ/m` is trivial, then `m = ±1` and every homotopy group is trivial.
        have := hk n hkn
        have hm : m.natAbs = 1 := Int.isUnit_iff_natAbs_eq.1
          (isUnit_of_dvd_one ((forall_zpow_eq_one_iff_dvd h f b hf x (d := 1)).1
            fun _ ↦ Subsingleton.elim _ _))
        obtain ⟨N, hN⟩ := (AddCommGrpCat.prop_isKilledBySomePower_iff _ _).1
          (isKilledBySomePower_homotopyGroup_sphereMappingCone (n := n + 1) h f b hf x (k + 1))
        have ha1 : a ^ ((m.natAbs : ℤ) ^ N) = 1 :=
          Additive.ofMul.injective (by rw [ofMul_zpow, ofMul_one]; exact hN _)
        rw [hm, Nat.cast_one, one_pow, zpow_one] at ha1
        exact ha (by rw [ha1, one_zpow])
    · -- A power of `|m|` annihilates `π_{ℓ+3}`, and divides a power of `d`.
      exact not_forall_exists_zpow_pow_ne_one_of_isKilledBySomePower
        (isKilledBySomePower_homotopyGroup_sphereMappingCone (n := n + 1) h f b hf x (ℓ + 1))
        (Int.natAbs_dvd.2 hmd) hℓ
  · -- The first nontrivial group `π_{n+3} ≅ ℤ/m` has an element with `a ^ d ≠ 1`.
    obtain ⟨a, ha⟩ := not_forall.1 ((forall_zpow_eq_one_iff_dvd h f b hf x).not.2 hmd)
    exact .of_zpow_ne_one (k := n) (fun j hj ↦ hconn (j + 3) (by omega)) a ha

end TauCeti
