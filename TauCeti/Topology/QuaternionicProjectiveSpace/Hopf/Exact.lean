/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import TauCeti.Topology.Homotopy.HomotopyGroup.Homeomorph
public import TauCeti.Topology.Homotopy.SerreFibration.Exact
public import TauCeti.Topology.QuaternionicProjectiveSpace.Hopf.Basic
import TauCeti.AlgebraicTopology.NotSimplyConnected
import TauCeti.AlgebraicTopology.Sphere.HomotopyGroup
import scripts.DocRoles

set_option doc.verso true

/-!
# The exact homotopy sequence of the quaternionic Hopf fibration $`S^3 \to S^{4n+3} \to HP^n`

The quaternionic Hopf fibration $`S^{4n+3} \to HP^n`, $`v \mapsto [v]`, is a Serre fibration whose
fibre over $`[v]` is the unit quaternions $`S^3`, through $`q \mapsto v q`
({name}`TauCeti.QuaternionicProjectiveSpace.mk_mem_serreFibrations`,
{name}`TauCeti.QuaternionicProjectiveSpace.hopfFiberHomeomorph`). This file reads off its exact
homotopy sequence, with the fibre replaced by $`S^3` and the fibre inclusion by the orbit map
$`q \mapsto v q`:

$`\cdots \to \pi_{k+1}(S^{4n+3}) \to \pi_{k+1}(HP^n) \to \pi_k(S^3) \to \pi_k(S^{4n+3}) \to \pi_k(HP^n) \to \cdots`,

with boundary map {forward}`TauCeti.QuaternionicProjectiveSpace.hopfBoundary`. The sphere
$`S^{4n+3}` is $`(4n + 2)`-connected
({name}`TauCeti.subsingleton_homotopyGroup_sphere_piLp_quaternion`), so the sequence gives:

* $`HP^n` is $`3`-connected: $`\pi_k(HP^n)` vanishes for $`k \le 3`
  ({forward}`TauCeti.QuaternionicProjectiveSpace.subsingleton_homotopyGroup`), since $`S^3` is
  $`2`-connected ({name}`TauCeti.subsingleton_homotopyGroup_sphere_quaternion`); in particular
  $`HP^n` is simply connected
  ({forward}`TauCeti.QuaternionicProjectiveSpace.instSimplyConnectedSpace`);
* for $`1 \le k \le 4n + 1` the boundary map $`\pi_{k+1}(HP^n) \to \pi_k(S^3)` is an isomorphism
  ({forward}`TauCeti.QuaternionicProjectiveSpace.hopfBoundaryMulEquiv`). For $`n \ge 1` and $`k = 3`
  this is $`\pi_4(HP^n) \cong \pi_3(S^3)`.

The degree-four specialization $`\pi_4(HP^n) \cong \pi_3(S^3)` fails for $`HP^0`, a point, which is
why the range of $`k` depends on $`n`.

The layout follows the exact sequence of the sphere bundle
$`\operatorname{SO}(n) \to \operatorname{SO}(1 + n) \to S^n` in
{module -checked}`TauCeti.Topology.Grassmannian.SphereBundle.Exact`.

Homotopy groups are indexed as in {name}`TauCeti.TopCat.fibrationBoundary`: $`\pi_k` is modelled on
the cube $`I^N` for a finite type $`N` of cardinality $`k`, and $`\pi_{k+1}` on
$`I^{\operatorname{Option}(N)}`. The groups of the sphere and of $`HP^n` are based at a unit vector
$`v` and at its class $`[v]`; in $`S^3` the base point is $`1`.

## Main definitions

* {forward}`TauCeti.QuaternionicProjectiveSpace.hopfBoundary`: the boundary map
  $`\pi_{k+1}(HP^n, [v]) \to \pi_k(S^3, 1)`.
* {forward}`TauCeti.QuaternionicProjectiveSpace.hopfBoundaryHom`: for $`k \ge 1`, the boundary map
  as a group homomorphism.
* {forward}`TauCeti.QuaternionicProjectiveSpace.hopfBoundaryMulEquiv`: for $`1 \le k \le 4n + 1`,
  the boundary map as an isomorphism $`\pi_{k+1}(HP^n, [v]) \simeq_{*} \pi_k(S^3, 1)` of groups.

## Main results

* {forward}`TauCeti.QuaternionicProjectiveSpace.mem_range_homotopyGroupMap_mk_iff`: exactness at
  $`\pi_{k+1}(HP^n)`.
* {forward}`TauCeti.QuaternionicProjectiveSpace.mem_range_hopfBoundary_iff`: exactness at
  $`\pi_k(S^3)`.
* {forward}`TauCeti.QuaternionicProjectiveSpace.mem_range_homotopyGroupMap_op_smul_iff`: exactness
  at $`\pi_k(S^{4n+3})`.
* {forward}`TauCeti.QuaternionicProjectiveSpace.subsingleton_homotopyGroup`: $`\pi_k(HP^n)` vanishes
  for $`1 \le k \le 3`.
* {forward}`TauCeti.QuaternionicProjectiveSpace.bijective_hopfBoundary`: for $`1 \le k \le 4n + 1`,
  the boundary map is bijective.

## References

* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Theorem 4.41 and the Hopf bundles of §4.2.
-/

public section

noncomputable section

open CategoryTheory Metric Set MulOpposite
open scoped Topology.Homotopy Quaternion

namespace TauCeti.QuaternionicProjectiveSpace

variable {n : ℕ} (v : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1) {N : Type*}

/-! ### The fibre -/

/-- The unit vector {lean}`v`, as the base point of the fibre of the Hopf fibration over $`[v]`. -/
private abbrev fiberPoint : (hopfHom n).fiber (mk n v) :=
  ⟨v, rfl⟩

/-- The identification of the fibre over $`[v]` with $`S^3` sends {lean}`v` to $`1`. -/
private theorem hopfFiberHomeomorph_symm_fiberPoint :
    (hopfFiberHomeomorph v).symm (fiberPoint v) = 1 :=
  (hopfFiberHomeomorph v).symm_apply_eq.2 (hopfFiberHomeomorph_one v).symm

variable (N) in
/-- The identification $`\pi_N(F, v) \simeq \pi_N(S^3, 1)` of the homotopy groups of the fibre $`F`
of the Hopf fibration over $`[v]` with those of the unit quaternions. -/
private def fiberEquiv :
    HomotopyGroup N ((hopfHom n).fiber (mk n v)) (fiberPoint v) ≃
      HomotopyGroup N (sphere (0 : ℍ) 1) 1 :=
  HomotopyGroup.homeomorphEquivOfEq (hopfFiberHomeomorph v).symm
    (hopfFiberHomeomorph_symm_fiberPoint v)

/-- {name}`fiberEquiv` preserves the class of the constant generalized loop. -/
private theorem fiberEquiv_mk_const :
    fiberEquiv v N ⟦GenLoop.const⟧ = (⟦GenLoop.const⟧ : HomotopyGroup N (sphere (0 : ℍ) 1) 1) :=
  congrArg _ (GenLoop.map_const _ _)

/-- The orbit map $`q \mapsto v q` of the unit quaternions on {lean}`v`, the fibre inclusion of the
Hopf fibration over $`[v]` read in $`S^3`. -/
private abbrev orbitMap : C(sphere (0 : ℍ) 1, sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1) :=
  ⟨fun q ↦ op q • v, continuous_op.smul continuous_const⟩

/-- The inverse of {name}`fiberEquiv` followed by the fibre inclusion is the map induced by the
orbit map $`q \mapsto v q`. -/
private theorem map_fiberι_fiberEquiv_symm (c : HomotopyGroup N (sphere (0 : ℍ) 1) 1) :
    HomotopyGroup.map ((hopfHom n).fiberι _).hom
        (TopCat.Hom.fiberι_apply (hopfHom n) _ (fiberPoint v)) ((fiberEquiv v N).symm c) =
      HomotopyGroup.map (orbitMap v) (one_smul _ v) c := by
  rw [fiberEquiv, HomotopyGroup.homeomorphEquivOfEq_symm_apply, HomotopyGroup.map_comp_apply]
  exact HomotopyGroup.map_congr
    (ContinuousMap.ext fun q ↦ (TopCat.Hom.fiberι_apply (hopfHom n) _
      (hopfFiberHomeomorph v q)).trans (coe_hopfFiberHomeomorph_apply v q)) _ _ c

/-! ### The boundary map -/

variable (N) in
/-- The *boundary map* $`\pi_{k+1}(HP^n, [v]) \to \pi_k(S^3, 1)` of the quaternionic Hopf fibration,
where $`k` is the cardinality of {lean}`N`. It is the boundary map of the Serre fibration
$`S^{4n+3} \to HP^n` ({name}`TauCeti.TopCat.fibrationBoundary`), read in the unit quaternions
through the identification $`q \mapsto v q` of $`S^3` with the fibre over $`[v]`. -/
def hopfBoundary [Finite N] :
    HomotopyGroup (Option N) (QuaternionicProjectiveSpace n) (mk n v) →
      HomotopyGroup N (sphere (0 : ℍ) 1) 1 :=
  fiberEquiv v N ∘ TopCat.fibrationBoundary (mk_mem_serreFibrations n) (fiberPoint v)

variable [Finite N]

/-- The boundary map of the Hopf fibration is the boundary map of the Serre fibration
$`S^{4n+3} \to HP^n`, read in $`S^3` through the identification
{name}`TauCeti.QuaternionicProjectiveSpace.hopfFiberHomeomorph` of the unit quaternions with the
fibre. -/
theorem hopfBoundary_apply (a : HomotopyGroup (Option N) (QuaternionicProjectiveSpace n) (mk n v)) :
    hopfBoundary v N a =
      HomotopyGroup.homeomorphEquivOfEq (hopfFiberHomeomorph v).symm
        ((hopfFiberHomeomorph v).symm_apply_eq.2 (hopfFiberHomeomorph_one v).symm)
        (TopCat.fibrationBoundary (mk_mem_serreFibrations n) ⟨v, rfl⟩ a) :=
  (rfl)

/-- The boundary map of the Hopf fibration sends the class of the constant loop to the class of
the constant loop. -/
@[simp]
theorem hopfBoundary_const :
    hopfBoundary v N
        (⟦GenLoop.const⟧ : HomotopyGroup (Option N) (QuaternionicProjectiveSpace n) (mk n v)) =
      ⟦GenLoop.const⟧ :=
  (congrArg (fiberEquiv v N) (TopCat.fibrationBoundary_const _)).trans (fiberEquiv_mk_const v)

/-- For $`k \ge 1`, the boundary map of the Hopf fibration is multiplicative. -/
theorem hopfBoundary_mul [DecidableEq N] [Nonempty N]
    (a a' : HomotopyGroup (Option N) (QuaternionicProjectiveSpace n) (mk n v)) :
    hopfBoundary v N (a * a') = hopfBoundary v N a * hopfBoundary v N a' := by
  -- The group structures on the homotopy groups of `TopCat.of X` and of `X` agree only after
  -- unfolding `TopCat.of`, which `rw` does not do, so the multiplicativity of the boundary is
  -- applied with `erw`.
  rw [hopfBoundary_apply, hopfBoundary_apply, hopfBoundary_apply]
  erw [TopCat.fibrationBoundary_mul]
  exact HomotopyGroup.map_mul _ _ _ _

variable (N) in
/-- For $`k \ge 1`, the boundary map $`\pi_{k+1}(HP^n, [v]) \to \pi_k(S^3, 1)` of the Hopf fibration
as a group homomorphism. -/
def hopfBoundaryHom [DecidableEq N] [Nonempty N] :
    HomotopyGroup (Option N) (QuaternionicProjectiveSpace n) (mk n v) →*
      HomotopyGroup N (sphere (0 : ℍ) 1) 1 :=
  MonoidHom.mk' (hopfBoundary v N) (hopfBoundary_mul v)

@[simp]
theorem coe_hopfBoundaryHom [DecidableEq N] [Nonempty N] :
    ⇑(hopfBoundaryHom v N) = hopfBoundary v N :=
  (rfl)

/-! ### Exactness -/

/-- *Exactness at $`\pi_{k+1}(HP^n)`.* A class of $`\pi_{k+1}(HP^n, [v])` comes from $`S^{4n+3}`
exactly when its boundary in $`\pi_k(S^3)` is trivial. -/
theorem mem_range_homotopyGroupMap_mk_iff
    {a : HomotopyGroup (Option N) (QuaternionicProjectiveSpace n) (mk n v)} :
    a ∈ range (HomotopyGroup.map (x := v) ⟨mk n, continuous_mk n⟩ rfl) ↔
      hopfBoundary v N a = (⟦GenLoop.const⟧ : HomotopyGroup N (sphere (0 : ℍ) 1) 1) :=
  (TopCat.mem_range_homotopyGroupMap_iff_fibrationBoundary_eq (e := fiberPoint v) _).trans
    ((fiberEquiv v N).injective.eq_iff' (fiberEquiv_mk_const v)).symm

/-- *Exactness at $`\pi_k(S^3)`.* A class of $`\pi_k(S^3, 1)` is a boundary exactly when it becomes
trivial in $`\pi_k(S^{4n+3}, v)` under the orbit map $`q \mapsto v q`. -/
theorem mem_range_hopfBoundary_iff {c : HomotopyGroup N (sphere (0 : ℍ) 1) 1} :
    c ∈ range (hopfBoundary v N) ↔
      HomotopyGroup.map ⟨fun q : sphere (0 : ℍ) 1 ↦ op q • v, continuous_op.smul continuous_const⟩
          (one_smul _ v) c =
        (⟦GenLoop.const⟧ : HomotopyGroup N (sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1) v) := by
  rw [hopfBoundary, range_comp, mem_image_equiv, ← map_fiberι_fiberEquiv_symm]
  exact TopCat.mem_range_fibrationBoundary_iff _

/-- *Exactness at $`\pi_k(S^{4n+3})`.* A class of $`\pi_k(S^{4n+3}, v)` comes from $`S^3` under the
orbit map $`q \mapsto v q` exactly when it becomes trivial in $`\pi_k(HP^n, [v])`. -/
theorem mem_range_homotopyGroupMap_op_smul_iff
    {d : HomotopyGroup N (sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1) v} :
    d ∈ range (HomotopyGroup.map (N := N) (x := 1)
        ⟨fun q : sphere (0 : ℍ) 1 ↦ op q • v, continuous_op.smul continuous_const⟩
        (one_smul _ v)) ↔
      HomotopyGroup.map ⟨mk n, continuous_mk n⟩ rfl d =
        (⟦GenLoop.const⟧ : HomotopyGroup N (QuaternionicProjectiveSpace n) (mk n v)) := by
  have h : range (HomotopyGroup.map (N := N) (x := 1) (y := v) (orbitMap v) (one_smul _ v)) =
      range (HomotopyGroup.map ((hopfHom n).fiberι _).hom
        (TopCat.Hom.fiberι_apply (hopfHom n) _ (fiberPoint v))) := by
    rw [← (fiberEquiv v N).symm.surjective.range_comp]
    exact congrArg range (funext fun c ↦ (map_fiberι_fiberEquiv_symm v c).symm)
  rw [h]
  exact TopCat.mem_range_homotopyGroupMap_fiberι_iff (mk_mem_serreFibrations n)

/-! ### Homotopy groups of $`HP^n` -/

/-- *$`HP^n` is $`3`-connected*: $`\pi_k(HP^n)` vanishes for $`1 \le k \le 3`, at every base point.
For $`n \ge 1` every class lifts to $`S^{4n+3}`, because its boundary lies in a vanishing homotopy
group of $`S^3`, and the homotopy groups of $`S^{4n+3}` vanish in these degrees; $`HP^0` is a point.
-/
theorem subsingleton_homotopyGroup (hN : Nat.card N < 3) (p : QuaternionicProjectiveSpace n) :
    Subsingleton (HomotopyGroup (Option N) (QuaternionicProjectiveSpace n) p) := by
  -- `HP⁰` is a point; for `n ≥ 1` the sphere `S⁴ⁿ⁺³` is `3`-connected.
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · infer_instance
  obtain ⟨w, rfl⟩ := mk_surjective n p
  have := subsingleton_homotopyGroup_sphere_quaternion (N := N) hN 1
  have := subsingleton_homotopyGroup_sphere_piLp_quaternion (N := Option N) (by simp; omega) w
  -- Every class is the image of the trivial class of `S⁴ⁿ⁺³`.
  have h (a : HomotopyGroup (Option N) (QuaternionicProjectiveSpace n) (mk n w)) :
      a = ⟦GenLoop.const⟧ := by
    obtain ⟨b, rfl⟩ :=
      (mem_range_homotopyGroupMap_mk_iff w (N := N) (a := a)).2 (Subsingleton.elim _ _)
    rw [Subsingleton.elim b ⟦GenLoop.const⟧]
    exact (HomotopyGroup.map_mk _ _ _).trans (congrArg _ (GenLoop.map_const _ _))
  exact ⟨fun a a' ↦ (h a).trans (h a').symm⟩

/-- *$`HP^n` is simply connected.* -/
instance instSimplyConnectedSpace : SimplyConnectedSpace (QuaternionicProjectiveSpace n) :=
  simplyConnectedSpace_iff_forall_subsingleton_fundamentalGroup.2
    ⟨inferInstance, fun p ↦
      have := subsingleton_homotopyGroup (N := Fin 0) (by simp) p
      (homotopyGroupEquivFundamentalGroupOfUnique (Option (Fin 0))).subsingleton_congr.1
        inferInstance⟩

/-- *The boundary map $`\pi_{k+1}(HP^n) \to \pi_k(S^3)` is bijective for $`1 \le k \le 4n + 1`.* In
particular $`\pi_4(HP^n) \cong \pi_3(S^3)` for $`n \ge 1`. -/
theorem bijective_hopfBoundary [Nonempty N] (hN : Nat.card N < 4 * n + 2) :
    Function.Bijective (hopfBoundary v N) := by
  classical
  refine ⟨?_, fun c ↦ ?_⟩
  · -- The kernel of the boundary is the image of `π_{k+1}(S⁴ⁿ⁺³)`, which is trivial.
    have := subsingleton_homotopyGroup_sphere_piLp_quaternion (N := Option N) (by simp; omega) v
    refine (injective_iff_map_eq_one (hopfBoundaryHom v N)).2 fun a ha ↦ ?_
    rw [coe_hopfBoundaryHom, _root_.HomotopyGroup.one_def] at ha
    obtain ⟨b, rfl⟩ := (mem_range_homotopyGroupMap_mk_iff v).2 ha
    rw [Subsingleton.elim b 1, HomotopyGroup.map_one]
  · -- Every class of the fibre dies in `π_k(S⁴ⁿ⁺³)`, which is trivial, so it is a boundary.
    have := subsingleton_homotopyGroup_sphere_piLp_quaternion (N := N) (by simp; omega) v
    exact (mem_range_hopfBoundary_iff v).2 (Subsingleton.elim _ _)

/-- For $`1 \le k \le 4n + 1`, the boundary map of the Hopf fibration as an isomorphism
$`\pi_{k+1}(HP^n, [v]) \simeq_{*} \pi_k(S^3, 1)` of groups. For $`n \ge 1` and $`k = 3` this is
$`\pi_4(HP^n) \cong \pi_3(S^3)`. -/
def hopfBoundaryMulEquiv [DecidableEq N] [Nonempty N] (hN : Nat.card N < 4 * n + 2) :
    HomotopyGroup (Option N) (QuaternionicProjectiveSpace n) (mk n v) ≃*
      HomotopyGroup N (sphere (0 : ℍ) 1) 1 :=
  MulEquiv.ofBijective (hopfBoundaryHom v N) (bijective_hopfBoundary v hN)

@[simp]
theorem hopfBoundaryMulEquiv_apply [DecidableEq N] [Nonempty N] (hN : Nat.card N < 4 * n + 2)
    (a : HomotopyGroup (Option N) (QuaternionicProjectiveSpace n) (mk n v)) :
    hopfBoundaryMulEquiv v hN a = hopfBoundary v N a :=
  (rfl)

end TauCeti.QuaternionicProjectiveSpace
