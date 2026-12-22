/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Int.ConditionallyCompleteOrder
public import TauCeti.Algebra.Module.GradedModule.Polynomial
public import TauCeti.Algebra.Module.GradedModule.Shift
public import TauCeti.Algebra.Module.Torsion.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Maximal non-torsion degree of a graded $`k[X]`-module

Let $`M` be a $`\mathbb{Z}`-graded module over a polynomial ring $`k[X]` in which $`X` lowers degree
by a fixed $`d`. The degrees of the homogeneous elements of $`M` that are not torsion form a set
{forward}`TauCeti.InternalGrading.nonTorsionDegrees` of $`G`. Its supremum
{forward}`TauCeti.InternalGrading.supNonTorsionDegree` of $`G` is attained, and hence is its maximal
non-torsion degree, when $`M` is finitely generated and not torsion (for instance, it is $`s` for
$`M` the tower $`k[X]` shifted so that $`1` sits in degree $`s`, direct sum a torsion module). This
is the algebraic invariant through which the concordance invariant $`\tau` of a knot is defined:
$`\tau(K)` is minus the maximal Alexander grading of a homogeneous non-torsion element of the
unblocked grid homology $`\operatorname{GH}^-(K)`, a finitely generated graded module over
$`\mathbb{F}[U]` on which $`U` lowers the Alexander grading by one.

The file shows that the invariant is well behaved without appeal to the structure theorem for
graded $`k[X]`-modules:

* when the coefficients $`k` form a domain over which $`M` is torsion-free and $`X` lowers degree by
  a nonzero $`d`, a homogeneous element is torsion exactly when a power of $`X` kills it
  ({forward (full := TauCeti.InternalGrading.mem_torsion_iff_exists_X_pow_smul_eq_zero)}`InternalGrading.mem_torsion_iff_exists_X_pow_smul_eq_zero`),
  because the terms $`c \cdot X^n \cdot x` of $`a \cdot x` lie in pairwise distinct degrees; so
  {forward}`TauCeti.InternalGrading.nonTorsionDegrees` of $`G` are the degrees of the homogeneous
  elements no power of $`X` kills
  ({forward (full := TauCeti.InternalGrading.mem_nonTorsionDegrees_iff_forall_X_pow_smul_ne_zero)}`InternalGrading.mem_nonTorsionDegrees_iff_forall_X_pow_smul_ne_zero`);
* in a finitely generated graded $`k[X]`-module on which $`X` lowers degree, the non-torsion degrees
  are bounded above
  ({forward (full := TauCeti.InternalGrading.bddAbove_nonTorsionDegrees)}`InternalGrading.bddAbove_nonTorsionDegrees`),
  so the supremum is attained as soon as $`M` is not torsion
  ({forward (full := TauCeti.InternalGrading.isGreatest_supNonTorsionDegree)}`InternalGrading.isGreatest_supNonTorsionDegree`);
* a homogeneous map of degree $`\delta` that reflects torsion raises the invariant by at least
  $`\delta`, as long as the source has a homogeneous non-torsion element and the non-torsion degrees
  of the target are bounded above
  ({forward (full := TauCeti.InternalGrading.supNonTorsionDegree_add_le)}`InternalGrading.supNonTorsionDegree_add_le`).
  This applies in particular when the map has a left inverse up to multiplication by a
  nonzerodivisor such as a power of $`X` ({name}`TauCeti.Submodule.comap_torsion_of_comp_eq_smul`),
  the shape of the bounds on $`\tau` coming from crossing changes and cobordisms; a graded
  isomorphism preserves the invariant
  ({forward (full := TauCeti.InternalGrading.supNonTorsionDegree_eq_of_linearEquiv)}`InternalGrading.supNonTorsionDegree_eq_of_linearEquiv`).

A torsion module has no homogeneous non-torsion element, and its invariant is $`0`
({forward (full := TauCeti.InternalGrading.supNonTorsionDegree_eq_zero_of_isTorsion)}`InternalGrading.supNonTorsionDegree_eq_zero_of_isTorsion`).
Finally, the polynomial ring itself, graded by minus the exponent, has the invariant $`0`
({forward (full := TauCeti.Polynomial.supNonTorsionDegree_negDegreeGrading)}`Polynomial.supNonTorsionDegree_negDegreeGrading`).

## Main definitions

* {forward}`TauCeti.InternalGrading.nonTorsionDegrees`: the degrees of homogeneous non-torsion
  elements.
* {forward}`TauCeti.InternalGrading.supNonTorsionDegree`: their supremum.

## References

* P. Ozsváth, A. Stipsicz, Z. Szabó, _Grid Homology for Knots and Links_, AMS Mathematical Surveys
  and Monographs 208, 2015, Chapter 6: the definition of $`\tau` as minus the maximal Alexander
  grading of a homogeneous non-torsion element of $`\operatorname{GH}^-`, and the crossing-change
  maps whose composites are multiplication by $`U`, from which the unknotting-number bound on
  $`\tau` follows.
-/

public section

open Polynomial

namespace TauCeti

namespace InternalGrading

section Defs

variable {k M : Type*} [CommSemiring k] [AddCommMonoid M] [Module k M] [Module k[X] M]

/-- The degrees in which a graded $`k[X]`-module has a homogeneous element that is not torsion. -/
def nonTorsionDegrees (G : InternalGrading k M ℤ) : Set ℤ :=
  {p | ∃ x ∈ G.piece p, x ∉ Submodule.torsion k[X] M}

/-- The supremum of the degrees in which a graded $`k[X]`-module has a homogeneous non-torsion
element. When that set is nonempty and bounded above, this is its maximal element; those conditions
hold for a finitely generated module that is not torsion and on which {name}`X` lowers degree
({forward}`InternalGrading.isGreatest_supNonTorsionDegree`). -/
noncomputable def supNonTorsionDegree (G : InternalGrading k M ℤ) : ℤ :=
  sSup G.nonTorsionDegrees

/-- The supremal non-torsion degree is the supremum of the degrees of homogeneous non-torsion
elements. -/
theorem supNonTorsionDegree_def (G : InternalGrading k M ℤ) :
    G.supNonTorsionDegree = sSup G.nonTorsionDegrees :=
  (rfl)

/-- Membership in {lean}`G.nonTorsionDegrees`. -/
@[simp]
theorem mem_nonTorsionDegrees {G : InternalGrading k M ℤ} {p : ℤ} :
    p ∈ G.nonTorsionDegrees ↔ ∃ x ∈ G.piece p, x ∉ Submodule.torsion k[X] M :=
  Iff.rfl

/-- Shifting a grading by {lean}`c` subtracts {lean}`c` from every non-torsion degree. -/
@[simp]
theorem nonTorsionDegrees_shift (G : InternalGrading k M ℤ) (c : ℤ) :
    (G.shift c).nonTorsionDegrees = OrderIso.addRight (-c) '' G.nonTorsionDegrees := by
  ext p
  simp only [mem_nonTorsionDegrees, shift_piece, Set.mem_image]
  constructor
  · rintro ⟨x, hx, hxt⟩
    refine ⟨p + c, ⟨x, hx, hxt⟩, ?_⟩
    simp only [OrderIso.addRight_apply]
    omega
  · rintro ⟨q, ⟨x, hx, hxt⟩, rfl⟩
    refine ⟨x, ?_, hxt⟩
    have hqc : OrderIso.addRight (-c) q + c = q := by
      simp only [OrderIso.addRight_apply]
      omega
    rw [hqc]
    exact hx

/-- The supremal non-torsion degree decreases by {lean}`c` when the grading is shifted by {lean}`c`.
-/
@[simp]
theorem supNonTorsionDegree_shift (G : InternalGrading k M ℤ) (c : ℤ)
    (hne : G.nonTorsionDegrees.Nonempty) (hbdd : BddAbove G.nonTorsionDegrees) :
    (G.shift c).supNonTorsionDegree = G.supNonTorsionDegree - c := by
  rw [supNonTorsionDegree_def, nonTorsionDegrees_shift, ← OrderIso.map_csSup' _ hne hbdd,
    OrderIso.addRight_apply, supNonTorsionDegree_def, sub_eq_add_neg]

/-- A graded $`k[X]`-module has a homogeneous non-torsion element exactly when it is not torsion:
if every homogeneous component of $`x` is torsion, then so is their sum $`x`. -/
@[simp]
theorem nonTorsionDegrees_nonempty_iff (G : InternalGrading k M ℤ) :
    G.nonTorsionDegrees.Nonempty ↔ ¬Module.IsTorsion k[X] M := by
  classical
  constructor
  · rintro ⟨p, x, -, hx⟩ hM
    exact hx ((Submodule.mem_torsion_iff x).mpr (@hM x))
  · intro hM
    obtain ⟨x, hx⟩ : ∃ x : M, x ∉ Submodule.torsion k[X] M := by
      by_contra! h
      exact hM fun ⦃x⦄ ↦ (Submodule.mem_torsion_iff x).mp (h x)
    by_contra hG
    refine hx (DirectSum.sum_support_decompose G.piece x ▸ Submodule.sum_mem _ fun p _ ↦ ?_)
    by_contra hp
    exact hG ⟨p, _, (DirectSum.decompose G.piece x p).property, hp⟩

/-- The supremal non-torsion degree of a torsion graded $`k[X]`-module is $`0`: there is no
homogeneous non-torsion element, and the supremum of the empty set of degrees is $`0`. -/
theorem supNonTorsionDegree_eq_zero_of_isTorsion (G : InternalGrading k M ℤ)
    (hT : Module.IsTorsion k[X] M) : G.supNonTorsionDegree = 0 := by
  rw [supNonTorsionDegree_def,
    Set.not_nonempty_iff_eq_empty.mp fun hne ↦ (nonTorsionDegrees_nonempty_iff G).mp hne hT,
    Int.csSup_empty]

end Defs

section Degree

variable {k M N : Type*} [CommSemiring k]
  [AddCommMonoid M] [Module k M] [Module k[X] M] [IsScalarTower k k[X] M]
  [AddCommMonoid N] [Module k N] [Module k[X] N] [IsScalarTower k k[X] N]
  {G : InternalGrading k M ℤ} {H : InternalGrading k N ℤ} {d : ℕ}

/-- In a finitely generated graded $`k[X]`-module on which {name}`X` lowers degree, the degrees of
the homogeneous non-torsion elements are bounded above. -/
theorem bddAbove_nonTorsionDegrees [Module.Finite k[X] M]
    (hX : ∀ ⦃p : ℤ⦄ ⦃x : M⦄, x ∈ G.piece p → (X : k[X]) • x ∈ G.piece (p - d)) :
    BddAbove G.nonTorsionDegrees := by
  refine BddAbove.mono ?_ (bddAbove_setOf_piece_ne_bot hX)
  rintro p ⟨x, hx, hxt⟩ hp
  apply hxt
  rw [hp, Submodule.mem_bot] at hx
  exact hx ▸ Submodule.zero_mem _

omit [IsScalarTower k k[X] M] [IsScalarTower k k[X] N] in
/-- The supremal non-torsion degree is the greatest non-torsion degree when the set of such
degrees is nonempty and bounded above. -/
theorem isGreatest_supNonTorsionDegree (hne : G.nonTorsionDegrees.Nonempty)
    (hbdd : BddAbove G.nonTorsionDegrees) :
    IsGreatest G.nonTorsionDegrees G.supNonTorsionDegree :=
  ⟨Int.csSup_mem hne hbdd, fun _ hp ↦ le_csSup hbdd hp⟩

omit [IsScalarTower k k[X] M] [IsScalarTower k k[X] N] in
/-- Every degree of a homogeneous non-torsion element is at most the maximal non-torsion degree. -/
theorem le_supNonTorsionDegree (hbdd : BddAbove G.nonTorsionDegrees) {p : ℤ}
    (hp : p ∈ G.nonTorsionDegrees) : p ≤ G.supNonTorsionDegree :=
  le_csSup hbdd hp

omit [IsScalarTower k k[X] M] [IsScalarTower k k[X] N] in
/-- A homogeneous map of degree {lean}`δ` that reflects torsion carries a homogeneous non-torsion
element of degree {lean}`p` to one of degree $`p + \delta`. -/
theorem add_mem_nonTorsionDegrees {f : M →ₗ[k[X]] N} {δ : ℤ}
    (hf : LinearMap.IsHomogeneous f G.piece H.piece δ)
    (hft : (Submodule.torsion k[X] N).comap f ≤ Submodule.torsion k[X] M) {p : ℤ}
    (hp : p ∈ G.nonTorsionDegrees) : p + δ ∈ H.nonTorsionDegrees := by
  obtain ⟨x, hx, hxt⟩ := hp
  exact ⟨f x, hf.map_mem hx, fun h ↦ hxt (hft h)⟩

omit [IsScalarTower k k[X] M] [IsScalarTower k k[X] N] in
/-- A homogeneous map of degree {lean}`δ` that reflects torsion raises the maximal non-torsion
degree by at least {lean}`δ`, provided the source has a homogeneous non-torsion element and the
non-torsion degrees of the target are bounded above (for instance by
{name}`bddAbove_nonTorsionDegrees` when the target is finitely generated and {name}`X` lowers degree
on it). By {name}`Submodule.comap_torsion_of_comp_eq_smul`, torsion is reflected as soon as the map
has a left inverse up to multiplication by a power of {name}`X`. -/
theorem supNonTorsionDegree_add_le (hne : G.nonTorsionDegrees.Nonempty)
    (hbdd : BddAbove H.nonTorsionDegrees) {f : M →ₗ[k[X]] N} {δ : ℤ}
    (hf : LinearMap.IsHomogeneous f G.piece H.piece δ)
    (hft : (Submodule.torsion k[X] N).comap f ≤ Submodule.torsion k[X] M) :
    G.supNonTorsionDegree + δ ≤ H.supNonTorsionDegree :=
  le_sub_iff_add_le.mp <| csSup_le hne fun _ hp ↦
    le_sub_iff_add_le.mpr (le_csSup hbdd (add_mem_nonTorsionDegrees hf hft hp))

omit [IsScalarTower k k[X] M] [IsScalarTower k k[X] N] in
/-- A graded isomorphism of graded $`k[X]`-modules identifies their non-torsion-degree sets. -/
theorem nonTorsionDegrees_eq_of_linearEquiv (e : M ≃ₗ[k[X]] N)
    (he : LinearMap.IsHomogeneous e.toLinearMap G.piece H.piece 0) :
    G.nonTorsionDegrees = H.nonTorsionDegrees := by
  have he' := he.linearEquiv_symm
  ext p
  constructor
  · rintro ⟨x, hx, hxt⟩
    refine ⟨e.toLinearMap x, by simpa only [add_zero] using he.map_mem hx, fun het ↦ hxt ?_⟩
    exact (Submodule.comap_torsion_of_comp_eq_smul (f := e.toLinearMap)
      (g := e.symm.toLinearMap) (one_mem _) (by simp)).le het
  · rintro ⟨y, hy, hyt⟩
    refine ⟨e.symm.toLinearMap y, by simpa only [add_zero] using he'.map_mem hy, fun het ↦ hyt ?_⟩
    exact (Submodule.comap_torsion_of_comp_eq_smul (f := e.symm.toLinearMap)
      (g := e.toLinearMap) (one_mem _) (by simp)).le het

omit [IsScalarTower k k[X] M] [IsScalarTower k k[X] N] in
/-- A graded isomorphism of graded $`k[X]`-modules preserves the supremal non-torsion degree. -/
theorem supNonTorsionDegree_eq_of_linearEquiv (e : M ≃ₗ[k[X]] N)
    (he : LinearMap.IsHomogeneous e.toLinearMap G.piece H.piece 0) :
    G.supNonTorsionDegree = H.supNonTorsionDegree := by
  rw [supNonTorsionDegree_def, supNonTorsionDegree_def,
    nonTorsionDegrees_eq_of_linearEquiv e he]

end Degree

section Domain

variable {k M : Type*} [CommSemiring k] [IsDomain k]
  [AddCommMonoid M] [Module k M] [Module k[X] M] [IsScalarTower k k[X] M]
  [Module.IsTorsionFree k M]
  {G : InternalGrading k M ℤ} {d : ℕ}

/-- When the coefficients {lean}`k` form a domain over which {lean}`M` is torsion-free, a
homogeneous element of a graded $`k[X]`-module on which {name}`X` lowers degree by a nonzero
{lean}`d` is torsion exactly when some power of {name}`X` kills it. -/
theorem mem_torsion_iff_exists_X_pow_smul_eq_zero (hd : d ≠ 0)
    (hX : ∀ ⦃p : ℤ⦄ ⦃x : M⦄, x ∈ G.piece p → (X : k[X]) • x ∈ G.piece (p - d))
    {p : ℤ} {x : M} (hx : x ∈ G.piece p) :
    x ∈ Submodule.torsion k[X] M ↔ ∃ n : ℕ, (X ^ n : k[X]) • x = 0 := by
  constructor
  · intro h
    obtain ⟨⟨a, ha⟩, hax⟩ := (Submodule.mem_torsion_iff x).mp h
    have ha0 : a ≠ 0 := nonZeroDivisors.ne_zero ha
    refine ⟨a.natDegree, ?_⟩
    have key := coe_decompose_smul_of_mem hd hX hx a a.natDegree
    rw [Submonoid.smul_def] at hax
    rw [hax, DirectSum.decompose_zero] at key
    exact (smul_eq_zero.mp key.symm).resolve_left (leadingCoeff_ne_zero.mpr ha0)
  · rintro ⟨n, hn⟩
    exact (Submodule.mem_torsion_iff x).mpr
      ⟨⟨X ^ n, pow_mem (mem_nonZeroDivisors_of_ne_zero X_ne_zero) n⟩, hn⟩

/-- When the coefficients {lean}`k` form a domain over which {lean}`M` is torsion-free, the degrees
of the homogeneous non-torsion elements are the degrees of the homogeneous elements that no power of
{name}`X` kills. -/
theorem mem_nonTorsionDegrees_iff_forall_X_pow_smul_ne_zero (hd : d ≠ 0)
    (hX : ∀ ⦃p : ℤ⦄ ⦃x : M⦄, x ∈ G.piece p → (X : k[X]) • x ∈ G.piece (p - d)) {p : ℤ} :
    p ∈ G.nonTorsionDegrees ↔ ∃ x ∈ G.piece p, ∀ n : ℕ, (X ^ n : k[X]) • x ≠ 0 := by
  refine exists_congr fun x ↦ and_congr_right fun hx ↦ ?_
  rw [mem_torsion_iff_exists_X_pow_smul_eq_zero hd hX hx, not_exists]

end Domain

end InternalGrading

namespace Polynomial

variable {k : Type*} [CommSemiring k] [Nontrivial k]

/-- The degrees of the homogeneous non-torsion elements of $`k[X]`, graded by
{name}`negDegreeGrading`, are the nonpositive integers: every nonzero homogeneous element is a
nonzero multiple of a monomial $`X^n`, of degree $`-n`. -/
@[simp]
theorem nonTorsionDegrees_negDegreeGrading :
    (negDegreeGrading k).nonTorsionDegrees = Set.Iic 0 := by
  ext p
  rw [InternalGrading.mem_nonTorsionDegrees, Set.mem_Iic]
  constructor
  · rintro ⟨x, hx, hxt⟩
    by_contra! hp
    refine hxt ?_
    obtain rfl : x = 0 := by
      ext n
      by_contra hn
      have := mem_negDegreeGrading_piece.mp hx n hn
      omega
    exact Submodule.zero_mem _
  · intro hp
    refine ⟨X ^ (-p).toNat, ?_, fun h ↦ ?_⟩
    · simp [Int.toNat_of_nonneg (neg_nonneg.mpr hp)]
    · obtain ⟨⟨a, ha⟩, h⟩ := (Submodule.mem_torsion_iff _).mp h
      rw [Submonoid.smul_def, smul_eq_mul] at h
      exact nonZeroDivisors.ne_zero (pow_mem X_mem_nonZeroDivisors _)
        (mem_nonZeroDivisors_iff_left.mp ha _ h)

/-- The top of the tower $`k[X]`, graded by {name}`negDegreeGrading`, sits in degree $`0`. -/
@[simp]
theorem supNonTorsionDegree_negDegreeGrading : (negDegreeGrading k).supNonTorsionDegree = 0 := by
  rw [InternalGrading.supNonTorsionDegree_def, nonTorsionDegrees_negDegreeGrading, csSup_Iic]

end Polynomial

end TauCeti
