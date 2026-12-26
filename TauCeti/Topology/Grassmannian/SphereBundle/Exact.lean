/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Grassmannian.SphereBundle.Basic
public import TauCeti.Topology.Homotopy.HomotopyGroup.Homeomorph
public import TauCeti.Topology.Homotopy.SerreFibration.Exact
import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.HomotopyGroup
import scripts.DocRoles

set_option doc.verso true

/-!
# The exact homotopy sequence of $`\operatorname{SO}(n) \to \operatorname{SO}(1 + n) \to S^n`

For $`n \ge 1`, evaluation on the first coordinate vector, $`A \mapsto A e_0`, is a Serre fibration
$`\operatorname{SO}(1 + n) \to S^n`
({name}`TauCeti.specialOrthogonalSphereMap_mem_serreFibrations`). Its fibre over $`e_0` is
$`\operatorname{SO}(n)`, embedded as the block subgroup
$`\operatorname{diag}(1, \operatorname{SO}(n))`
({name}`TauCeti.specialOrthogonalSphereFiberHomeomorph`). This file reads off the exact homotopy
sequence of a Serre fibration for this bundle, with the fibre replaced by $`\operatorname{SO}(n)`
and the fibre inclusion by the block embedding $`B \mapsto \operatorname{diag}(1, B)`:

$`\cdots \to \pi_{k+1}(\operatorname{SO}(1 + n)) \to \pi_{k+1}(S^n) \to \pi_k(\operatorname{SO}(n)) \to \pi_k(\operatorname{SO}(1 + n)) \to \pi_k(S^n) \to \cdots`,

all based at the identity and at $`e_0`. The boundary map is
{forward}`TauCeti.specialOrthogonalSphereBoundary`, and the sequence is exact at its three kinds of
terms.

The segment $`\pi_n(\operatorname{SO}(1 + n)) \to \pi_n(S^n) \to \pi_{n-1}(\operatorname{SO}(n))`
decides which classes of $`\pi_n(S^n)` come from $`\operatorname{SO}(1 + n)`. For $`k \ge 1`, if the
boundary of a class $`a \in \pi_{k+1}(S^n)` has finite order, for instance because
$`\pi_k(\operatorname{SO}(n))` is a torsion group, then a positive power of $`a` comes from
$`\operatorname{SO}(1 + n)`
({forward}`TauCeti.exists_pow_mem_range_homotopyGroupMap_specialOrthogonalSphereMap_of_isOfFinOrder`).
If $`\pi_k(\operatorname{SO}(n))` is trivial, every class of $`\pi_{k+1}(S^n)` comes from
$`\operatorname{SO}(1 + n)`. Since $`\pi_2(\operatorname{SO}(3)) = 0`, this is the case for
$`\pi_3(\operatorname{SO}(4)) \to \pi_3(S^3)`
({forward}`TauCeti.surjective_homotopyGroupMap_specialOrthogonalSphereMap_three`).

Homotopy groups are indexed as in {name}`TauCeti.TopCat.fibrationBoundary`: $`\pi_k` is modelled on
the cube $`I^N` for a finite type $`N` of cardinality $`k`, and $`\pi_{k+1}` on
$`I^{\operatorname{Option}(N)}`.

## Main definitions

* {forward}`TauCeti.specialOrthogonalSphereBoundary`: the boundary map
  $`\pi_{k+1}(S^n, e_0) \to \pi_k(\operatorname{SO}(n), 1)`.
* {forward}`TauCeti.specialOrthogonalSphereBoundaryHom`: for $`k \ge 1`, the boundary map as a group
  homomorphism.

## Main results

* {forward}`TauCeti.mem_range_homotopyGroupMap_specialOrthogonalSphereMap_iff`: exactness at
  $`\pi_{k+1}(S^n)`.
* {forward}`TauCeti.mem_range_specialOrthogonalSphereBoundary_iff`: exactness at
  $`\pi_k(\operatorname{SO}(n))`.
* {forward}`TauCeti.mem_range_homotopyGroupMap_fromBlocksOne_iff`: exactness at
  $`\pi_k(\operatorname{SO}(1 + n))`.
* {forward}`TauCeti.specialOrthogonalSphereBoundary_apply`: the boundary map is the boundary map of
  the Serre fibration $`A \mapsto A e_0`, read in $`\operatorname{SO}(n)`.
* {forward}`TauCeti.specialOrthogonalSphereBoundary_mul`: for $`k \ge 1` the boundary is
  multiplicative.
* {forward}`TauCeti.surjective_homotopyGroupMap_specialOrthogonalSphereMap`: if
  $`\pi_k(\operatorname{SO}(n))` is trivial, every class of $`\pi_{k+1}(S^n)` comes from
  $`\operatorname{SO}(1 + n)`.
* {forward}`TauCeti.exists_pow_mem_range_homotopyGroupMap_specialOrthogonalSphereMap_of_isOfFinOrder`:
  a positive power of a class whose boundary has finite order comes from
  $`\operatorname{SO}(1 + n)`.
* {forward}`TauCeti.surjective_homotopyGroupMap_specialOrthogonalSphereMap_three`:
  $`\pi_3(\operatorname{SO}(4)) \to \pi_3(S^3)` is surjective.

## References

* A. Hatcher, _Algebraic Topology_, Cambridge University Press, 2002, Theorem 4.41 and §4.2.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Proposition 6.34 and Lemma 6.35.
-/

public section

noncomputable section

open CategoryTheory Matrix Metric Set
open scoped Topology.Homotopy

namespace TauCeti

variable {n : ℕ}

/-! ### The boundary map -/

/-- The evaluation map $`\operatorname{SO}(1 + n) \to S^n`, $`A \mapsto A e_0`, as a morphism of
{name}`TopCat`, to which the exact homotopy sequence of a Serre fibration applies. -/
private abbrev sphereHom (n : ℕ) :
    _root_.TopCat.of (specialOrthogonalGroup (Fin (1 + n)) ℝ) ⟶
      _root_.TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (1 + n))) 1) :=
  _root_.TopCat.ofHom ⟨specialOrthogonalSphereMap n, continuous_specialOrthogonalSphereMap n⟩

/-- The identity, as the base point of the fibre of {lean}`sphereHom n` over $`e_0`. -/
private abbrev fiberOne (n : ℕ) : (sphereHom n).fiber (specialOrthogonalSphereMap n 1) :=
  ⟨1, rfl⟩

/-- The fibre of $`A \mapsto A e_0` over $`e_0`, homeomorphic to $`\operatorname{SO}(n)`. -/
private def fiberHomeomorph (n : ℕ) :
    (sphereHom n).fiber (specialOrthogonalSphereMap n 1) ≃ₜ specialOrthogonalGroup (Fin n) ℝ :=
  (specialOrthogonalSphereFiberHomeomorph n).symm

private theorem fiberHomeomorph_fiberOne : fiberHomeomorph n (fiberOne n) = 1 :=
  (specialOrthogonalSphereFiberHomeomorph n).symm_apply_eq.2
    specialOrthogonalSphereFiberHomeomorph_one.symm

variable (n) in
/-- The *boundary map* $`\pi_{k+1}(S^n, e_0) \to \pi_k(\operatorname{SO}(n), 1)` of the sphere
bundle $`\operatorname{SO}(n) \to \operatorname{SO}(1 + n) \to S^n`, for $`n \ge 1`, where $`k` is
the cardinality of {lean}`N`. It is the boundary map of the Serre fibration $`A \mapsto A e_0`
({name}`TauCeti.TopCat.fibrationBoundary`), read in $`\operatorname{SO}(n)` through
{name}`TauCeti.specialOrthogonalSphereFiberHomeomorph`
({name}`TauCeti.TopCat.fibrationBoundaryOfHomeomorph`). -/
def specialOrthogonalSphereBoundary [NeZero n] (N : Type*) [Finite N] :
    HomotopyGroup (Option N) (sphere (0 : EuclideanSpace ℝ (Fin (1 + n))) 1)
        (specialOrthogonalSphereMap n 1) →
      HomotopyGroup N (specialOrthogonalGroup (Fin n) ℝ) 1 :=
  TopCat.fibrationBoundaryOfHomeomorph N specialOrthogonalSphereMap_mem_serreFibrations
    (fiberHomeomorph n) fiberHomeomorph_fiberOne

variable {N : Type*} [Finite N]

/-- The boundary map of the sphere bundle is the boundary map of the Serre fibration
$`A \mapsto A e_0`, read in $`\operatorname{SO}(n)` through the identification
{name}`TauCeti.specialOrthogonalSphereFiberHomeomorph` of the fibre with $`\operatorname{SO}(n)`. -/
theorem specialOrthogonalSphereBoundary_apply [NeZero n]
    (a : HomotopyGroup (Option N) (sphere (0 : EuclideanSpace ℝ (Fin (1 + n))) 1)
      (specialOrthogonalSphereMap n 1)) :
    specialOrthogonalSphereBoundary n N a =
      HomotopyGroup.homeomorphEquivOfEq (specialOrthogonalSphereFiberHomeomorph n).symm
        ((specialOrthogonalSphereFiberHomeomorph n).symm_apply_eq.2
          specialOrthogonalSphereFiberHomeomorph_one.symm)
        (TopCat.fibrationBoundary specialOrthogonalSphereMap_mem_serreFibrations ⟨1, rfl⟩ a) :=
  TopCat.fibrationBoundaryOfHomeomorph_apply specialOrthogonalSphereMap_mem_serreFibrations
    (fiberHomeomorph n) fiberHomeomorph_fiberOne a

/-- The boundary map of the sphere bundle sends the class of the constant loop to the class of
the constant loop. -/
@[simp]
theorem specialOrthogonalSphereBoundary_const [NeZero n] :
    specialOrthogonalSphereBoundary n N
        (⟦GenLoop.const⟧ : HomotopyGroup (Option N)
          (sphere (0 : EuclideanSpace ℝ (Fin (1 + n))) 1) (specialOrthogonalSphereMap n 1)) =
      ⟦GenLoop.const⟧ :=
  TopCat.fibrationBoundaryOfHomeomorph_const specialOrthogonalSphereMap_mem_serreFibrations
    (fiberHomeomorph n) fiberHomeomorph_fiberOne

/-- For $`k \ge 1`, the boundary map $`\pi_{k+1}(S^n, e_0) \to \pi_k(\operatorname{SO}(n), 1)` of
the sphere bundle is multiplicative. -/
theorem specialOrthogonalSphereBoundary_mul [NeZero n] [DecidableEq N] [Nonempty N]
    (a a' : HomotopyGroup (Option N) (sphere (0 : EuclideanSpace ℝ (Fin (1 + n))) 1)
      (specialOrthogonalSphereMap n 1)) :
    specialOrthogonalSphereBoundary n N (a * a') =
      specialOrthogonalSphereBoundary n N a * specialOrthogonalSphereBoundary n N a' := by
  -- The group structures on the homotopy groups of `TopCat.of X` and of `X` agree only after
  -- unfolding `TopCat.of`, which `rw` does not do; checking it by `exact` times out, so the
  -- multiplicativity of the boundary is applied with `erw`.
  rw [specialOrthogonalSphereBoundary]
  erw [TopCat.fibrationBoundaryOfHomeomorph_mul]

variable (n N) in
/-- For $`k \ge 1`, the boundary map $`\pi_{k+1}(S^n, e_0) \to \pi_k(\operatorname{SO}(n), 1)` of
the sphere bundle as a group homomorphism. -/
def specialOrthogonalSphereBoundaryHom [NeZero n] [DecidableEq N] [Nonempty N] :
    HomotopyGroup (Option N) (sphere (0 : EuclideanSpace ℝ (Fin (1 + n))) 1)
        (specialOrthogonalSphereMap n 1) →*
      HomotopyGroup N (specialOrthogonalGroup (Fin n) ℝ) 1 :=
  MonoidHom.mk' (specialOrthogonalSphereBoundary n N) specialOrthogonalSphereBoundary_mul

@[simp]
theorem coe_specialOrthogonalSphereBoundaryHom [NeZero n] [DecidableEq N] [Nonempty N] :
    ⇑(specialOrthogonalSphereBoundaryHom n N) = specialOrthogonalSphereBoundary n N :=
  (rfl)

/-- For $`k \ge 1`, the boundary map of the sphere bundle sends the identity to the identity. -/
@[simp]
theorem specialOrthogonalSphereBoundary_one [NeZero n] [DecidableEq N] [Nonempty N] :
    specialOrthogonalSphereBoundary n N 1 = 1 :=
  map_one (specialOrthogonalSphereBoundaryHom n N)

/-- For $`k \ge 1`, the boundary map of the sphere bundle commutes with powers. -/
@[simp]
theorem specialOrthogonalSphereBoundary_pow [NeZero n] [DecidableEq N] [Nonempty N]
    (a : HomotopyGroup (Option N) (sphere (0 : EuclideanSpace ℝ (Fin (1 + n))) 1)
      (specialOrthogonalSphereMap n 1)) (k : ℕ) :
    specialOrthogonalSphereBoundary n N (a ^ k) = specialOrthogonalSphereBoundary n N a ^ k :=
  map_pow (specialOrthogonalSphereBoundaryHom n N) a k

/-- For $`k \ge 1`, the boundary map of the sphere bundle commutes with inverses. -/
@[simp]
theorem specialOrthogonalSphereBoundary_inv [NeZero n] [DecidableEq N] [Nonempty N]
    (a : HomotopyGroup (Option N) (sphere (0 : EuclideanSpace ℝ (Fin (1 + n))) 1)
      (specialOrthogonalSphereMap n 1)) :
    specialOrthogonalSphereBoundary n N a⁻¹ = (specialOrthogonalSphereBoundary n N a)⁻¹ :=
  map_inv (specialOrthogonalSphereBoundaryHom n N) a

/-! ### Exactness -/

/-- *Exactness at $`\pi_{k+1}(S^n)`.* A class of $`\pi_{k+1}(S^n, e_0)` comes from
$`\operatorname{SO}(1 + n)` exactly when its boundary in $`\pi_k(\operatorname{SO}(n))` is trivial.
-/
theorem mem_range_homotopyGroupMap_specialOrthogonalSphereMap_iff [NeZero n]
    {a : HomotopyGroup (Option N) (sphere (0 : EuclideanSpace ℝ (Fin (1 + n))) 1)
      (specialOrthogonalSphereMap n 1)} :
    a ∈ range (HomotopyGroup.map
        ⟨specialOrthogonalSphereMap n, continuous_specialOrthogonalSphereMap n⟩ rfl) ↔
      specialOrthogonalSphereBoundary n N a =
        (⟦GenLoop.const⟧ : HomotopyGroup N (specialOrthogonalGroup (Fin n) ℝ) 1) :=
  TopCat.mem_range_homotopyGroupMap_iff_fibrationBoundaryOfHomeomorph_eq
    specialOrthogonalSphereMap_mem_serreFibrations fiberHomeomorph_fiberOne

/-- *Exactness at $`\pi_k(\operatorname{SO}(n))`.* A class of $`\pi_k(\operatorname{SO}(n), 1)` is a
boundary exactly when it becomes trivial in $`\operatorname{SO}(1 + n)` under the block embedding
$`B \mapsto \operatorname{diag}(1, B)`. -/
theorem mem_range_specialOrthogonalSphereBoundary_iff [NeZero n]
    {c : HomotopyGroup N (specialOrthogonalGroup (Fin n) ℝ) 1} :
    c ∈ range (specialOrthogonalSphereBoundary n N) ↔
      HomotopyGroup.map ⟨SpecialOrthogonalGroup.fromBlocksOne ℝ 1 n,
          finiteOrthonormalFrame.continuous_fromBlocksOne n⟩
          (map_one (SpecialOrthogonalGroup.fromBlocksOne ℝ 1 n)) c =
        (⟦GenLoop.const⟧ : HomotopyGroup N (specialOrthogonalGroup (Fin (1 + n)) ℝ) 1) :=
  TopCat.mem_range_fibrationBoundaryOfHomeomorph_iff specialOrthogonalSphereMap_mem_serreFibrations
    fiberHomeomorph_fiberOne (fun B ↦ (coe_specialOrthogonalSphereFiberHomeomorph_apply B).symm) _

/-- *Exactness at $`\pi_k(\operatorname{SO}(1 + n))`.* A class of
$`\pi_k(\operatorname{SO}(1 + n), 1)` comes from $`\operatorname{SO}(n)` under the block embedding
$`B \mapsto \operatorname{diag}(1, B)` exactly when it becomes trivial in $`\pi_k(S^n, e_0)`. -/
theorem mem_range_homotopyGroupMap_fromBlocksOne_iff [NeZero n]
    {d : HomotopyGroup N (specialOrthogonalGroup (Fin (1 + n)) ℝ) 1} :
    d ∈ range (HomotopyGroup.map ⟨SpecialOrthogonalGroup.fromBlocksOne ℝ 1 n,
        finiteOrthonormalFrame.continuous_fromBlocksOne n⟩
        (map_one (SpecialOrthogonalGroup.fromBlocksOne ℝ 1 n))) ↔
      HomotopyGroup.map ⟨specialOrthogonalSphereMap n, continuous_specialOrthogonalSphereMap n⟩
        rfl d =
        (⟦GenLoop.const⟧ : HomotopyGroup N (sphere (0 : EuclideanSpace ℝ (Fin (1 + n))) 1)
          (specialOrthogonalSphereMap n 1)) :=
  TopCat.mem_range_homotopyGroupMap_of_homeomorph_iff specialOrthogonalSphereMap_mem_serreFibrations
    fiberHomeomorph_fiberOne (fun B ↦ (coe_specialOrthogonalSphereFiberHomeomorph_apply B).symm) _

/-! ### Classes of $`\operatorname{SO}(1 + n)` over the sphere -/

/-- *A positive power of a class lifts to $`\operatorname{SO}(1 + n)` when its boundary has finite
order.* For $`k \ge 1`, if the boundary of $`a \in \pi_{k+1}(S^n, e_0)` in
$`\pi_k(\operatorname{SO}(n))` has finite order, then some positive power of {lean}`a` comes from
$`\pi_{k+1}(\operatorname{SO}(1 + n), 1)`. When $`\pi_k(\operatorname{SO}(n))` is a torsion group
this applies to every {lean}`a`. -/
theorem exists_pow_mem_range_homotopyGroupMap_specialOrthogonalSphereMap_of_isOfFinOrder
    [NeZero n]
    [DecidableEq N] [Nonempty N]
    {a : HomotopyGroup (Option N) (sphere (0 : EuclideanSpace ℝ (Fin (1 + n))) 1)
      (specialOrthogonalSphereMap n 1)}
    (ha : IsOfFinOrder (specialOrthogonalSphereBoundary n N a)) :
    ∃ k, 0 < k ∧ a ^ k ∈ range (HomotopyGroup.map
      ⟨specialOrthogonalSphereMap n, continuous_specialOrthogonalSphereMap n⟩ rfl) := by
  obtain ⟨k, hk, hak⟩ := isOfFinOrder_iff_pow_eq_one.1 ha
  refine ⟨k, hk, mem_range_homotopyGroupMap_specialOrthogonalSphereMap_iff.2 ?_⟩
  rw [specialOrthogonalSphereBoundary_pow, hak, HomotopyGroup.mk_const_eq_one]

/-- If $`\pi_k(\operatorname{SO}(n))` is trivial, then every class of $`\pi_{k+1}(S^n, e_0)` comes
from $`\pi_{k+1}(\operatorname{SO}(1 + n), 1)`. -/
theorem surjective_homotopyGroupMap_specialOrthogonalSphereMap [NeZero n]
    [Subsingleton (HomotopyGroup N (specialOrthogonalGroup (Fin n) ℝ) 1)] :
    Function.Surjective (HomotopyGroup.map (N := Option N) (x := 1)
      ⟨specialOrthogonalSphereMap n, continuous_specialOrthogonalSphereMap n⟩ rfl) := fun _ ↦
  mem_range_homotopyGroupMap_specialOrthogonalSphereMap_iff.2 (Subsingleton.elim _ _)

/-- *$`\pi_3(\operatorname{SO}(4)) \to \pi_3(S^3)` is surjective.* Since
$`\pi_2(\operatorname{SO}(3)) = 0`, every class of $`\pi_3(S^3)` comes from $`\operatorname{SO}(4)`
under $`A \mapsto A e_0`. Here $`\pi_3` is modelled on $`I^{\operatorname{Option}(N)}` for a type
{lean}`N` with two elements. -/
theorem surjective_homotopyGroupMap_specialOrthogonalSphereMap_three {N : Type*}
    (hN : Nat.card N = 2) :
    Function.Surjective (HomotopyGroup.map (N := Option N) (x := 1)
      ⟨specialOrthogonalSphereMap 3, continuous_specialOrthogonalSphereMap 3⟩ rfl) :=
  have : Finite N := Nat.finite_of_card_ne_zero (by omega)
  have := subsingleton_homotopyGroup_specialOrthogonalGroup_three hN 1
  surjective_homotopyGroupMap_specialOrthogonalSphereMap

end TauCeti
