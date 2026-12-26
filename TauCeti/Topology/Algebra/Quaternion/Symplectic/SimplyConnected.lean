/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Sphere.HomotopyGroup
public import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Basic
public import TauCeti.Topology.Algebra.Quaternion.Symplectic.FirstColumn
public import TauCeti.Topology.Homotopy.SerreFibration.Connected
public import TauCeti.Topology.Homotopy.SerreFibration.TotalSpace
import scripts.DocRoles

set_option doc.verso true

/-!
# Connectivity and homotopy stability of the compact symplectic groups

The first-column projection $`\operatorname{Sp}(n + 1) \to S^{4n + 3}` is locally trivial with fibre
$`\operatorname{Sp}(n)` ({name}`TauCeti.exists_trivialization_quaternionUnitaryFirstColumn`), and
hence a Serre fibration ({name}`TauCeti.quaternionUnitaryFirstColumn_mem_serreFibrations`). Every
base sphere $`S^{4n + 3}` ($`n \ge 0`) has real dimension at least $`3`, so it is $`2`-connected
({name}`TauCeti.subsingleton_homotopyGroup_sphere_piLp_quaternion`).

Starting from the one-point group $`\operatorname{Sp}(0)`, induction along the fibration tower
$`\operatorname{Sp}(0) \to \operatorname{Sp}(1) \to \operatorname{Sp}(2) \to \cdots` shows that the
compact symplectic group $`\operatorname{Sp}(\iota)` = {forward_lean}`unitary (Matrix ι ι ℍ)` is
$`2`-connected for every finite index type $`\iota`
({forward}`TauCeti.subsingleton_homotopyGroup_unitary_matrix_quaternion`), and in particular simply
connected — hence path-connected and connected
({forward}`TauCeti.instSimplyConnectedSpaceUnitaryMatrixQuaternion`).

Furthermore, since $`S^{4n + 3}` is $`(4n + 2)`-connected, the long exact homotopy sequence of the
first-column fibration implies that the block-diagonal embedding
$`\operatorname{Sp}(n) \to \operatorname{Sp}(n + 1)`, $`B \mapsto \operatorname{diag}(1, B)`, is
$`(4n + 2)`-connected ({forward}`TauCeti.isNConnected_unitaryOneBlockSucc_quaternion`): it induces
bijections on $`\pi_k` for $`k < 4n + 2` and a surjection for $`k = 4n + 2`.

## Main results

* {forward}`TauCeti.subsingleton_homotopyGroup_unitary_matrix_quaternion`:
  $`\operatorname{unitary}(\operatorname{Matrix}(\iota, \iota, \mathbb{H}))` is $`2`-connected
  ($`\pi_N(\operatorname{Sp}(\iota), A)` is trivial whenever {forward_lean}`Nat.card N ≤ 2`).
* {forward}`TauCeti.instSimplyConnectedSpaceUnitaryMatrixQuaternion`:
  $`\operatorname{unitary}(\operatorname{Matrix}(\iota, \iota, \mathbb{H}))` is simply connected
  (and hence path-connected and connected) for every finite index type $`\iota`.
* {forward}`TauCeti.isNConnected_unitaryOneBlockSucc_quaternion`: the block-diagonal embedding
  $`\operatorname{Sp}(n) \to \operatorname{Sp}(n + 1)` is $`(4n + 2)`-connected.

## References

* N. Steenrod, _The Topology of Fibre Bundles_, Princeton University Press, 1951, §7.6 and §25.4.
* C. Chevalley, _Theory of Lie Groups I_, Princeton University Press, 1946, Chapter II, §VIII,
  Theorem 5.
* A. Hatcher, _Algebraic Topology_, Cambridge University Press, 2002, §4.2, Theorem 4.41 and
  Example 4.55.
* The fibre-inclusion stability argument follows
  {name (scope := "TauCeti.Topology.Grassmannian.StiefelFibration.Stability")}`TauCeti.Matrix.SpecialOrthogonalGroup.isNConnected_fromBlocksOne`
  in {module -checked}`TauCeti.Topology.Grassmannian.StiefelFibration.Stability`.
-/

public section

noncomputable section

open Metric CategoryTheory
open scoped Quaternion Topology Topology.Homotopy

namespace TauCeti

section Connectivity

private theorem subsingleton_homotopyGroup_unitary_matrix_fin_quaternion
    {N : Type*} [Finite N] (hN : Nat.card N ≤ 2) :
    ∀ (n : ℕ) (A : unitary (Matrix (Fin n) (Fin n) ℍ)),
      Subsingleton (HomotopyGroup N (unitary (Matrix (Fin n) (Fin n) ℍ)) A)
  | 0, _ => inferInstance
  | n + 1, A =>
    subsingleton_homotopyGroup_of_exists_trivialization
      exists_trivialization_quaternionUnitaryFirstColumn A
      (subsingleton_homotopyGroup_sphere_piLp_quaternion (by simp; omega) _)
      (subsingleton_homotopyGroup_unitary_matrix_fin_quaternion hN n)

/-- *The compact symplectic group $`\operatorname{Sp}(\iota)` is $`2`-connected*: its homotopy set
$`\pi_N(\operatorname{Sp}(\iota), A)` is trivial whenever {lean}`Nat.card N ≤ 2` (in particular
$`\pi_0`, $`\pi_1`, and $`\pi_2` vanish at every basepoint). -/
theorem subsingleton_homotopyGroup_unitary_matrix_quaternion
    {ι : Type*} [Fintype ι] [DecidableEq ι] {N : Type*} (hN : Nat.card N ≤ 2)
    (A : unitary (Matrix ι ι ℍ)) :
    Subsingleton (HomotopyGroup N (unitary (Matrix ι ι ℍ)) A) := by
  by_cases hfin : Finite N
  swap
  · have := not_finite_iff_infinite.1 hfin
    infer_instance
  let e := (Matrix.unitaryReindexContinuousMulEquiv ℍ (Fintype.equivFin ι)).toHomeomorph
  have := subsingleton_homotopyGroup_unitary_matrix_fin_quaternion hN (Fintype.card ι) (e A)
  exact (HomotopyGroup.homeomorphEquiv (N := N) e A).subsingleton

/-- *The compact symplectic group $`\operatorname{Sp}(\iota)` is simply connected* (and therefore
path-connected and connected) for every finite index type {lean}`ι`. -/
instance instSimplyConnectedSpaceUnitaryMatrixQuaternion
    {ι : Type*} [Fintype ι] [DecidableEq ι] :
    SimplyConnectedSpace (unitary (Matrix ι ι ℍ)) := by
  have : PathConnectedSpace (unitary (Matrix ι ι ℍ)) :=
    (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero (N := Fin 0)
      (1 : unitary (Matrix ι ι ℍ))).2
      (subsingleton_homotopyGroup_unitary_matrix_quaternion (by simp) 1)
  have : Subsingleton (π_ 1 (unitary (Matrix ι ι ℍ)) 1) :=
    subsingleton_homotopyGroup_unitary_matrix_quaternion (by simp) 1
  have : Subsingleton (_root_.FundamentalGroup (unitary (Matrix ι ι ℍ)) 1) :=
    HomotopyGroup.pi1EquivFundamentalGroup.symm.subsingleton
  exact simplyConnectedSpace_of_subsingleton_fundamentalGroup (1 : unitary (Matrix ι ι ℍ))

/-- *Homotopy stability of the compact symplectic groups.* The block-diagonal embedding
$`\operatorname{Sp}(n) \to \operatorname{Sp}(n + 1)`, $`B \mapsto \operatorname{diag}(1, B)`, is
$`(4n + 2)`-connected: it induces bijections on $`\pi_k` for $`k < 4n + 2` and a surjection for
$`k = 4n + 2`. -/
theorem isNConnected_unitaryOneBlockSucc_quaternion (n : ℕ) :
    (⟨Matrix.unitaryOneBlockSucc ℍ n, Matrix.continuous_unitaryOneBlockSucc⟩ :
      C(unitary (Matrix (Fin n) (Fin n) ℍ),
        unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ))).IsNConnected (4 * n + 2) := by
  let p : _root_.TopCat.of (unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ)) ⟶
      _root_.TopCat.of (sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1) :=
    _root_.TopCat.ofHom
      ⟨quaternionUnitaryFirstColumn n, continuous_quaternionUnitaryFirstColumn n⟩
  have hfib : (p.fiberι (quaternionUnitaryFirstColumn n 1)).hom.IsNConnected (4 * n + 2) :=
    TopCat.isNConnected_fiberι_of_mem_serreFibrations
      (quaternionUnitaryFirstColumn_mem_serreFibrations n) fun k hk ↦
        subsingleton_homotopyGroup_sphere_piLp_quaternion (by simp; omega) _
  let φ := quaternionUnitaryFirstColumnFiberHomeomorph n
  convert hfib.comp (φ.toHomotopyEquiv.isWeakHomotopyEquivalence.isNConnected (4 * n + 2))
    using 1
  ext B : 1
  exact (coe_quaternionUnitaryFirstColumnFiberHomeomorph_apply B).symm.trans
    (TopCat.Hom.fiberι_apply p _ (φ B)).symm

end Connectivity

end TauCeti
