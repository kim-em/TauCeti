/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Sl2.EigenspaceMap
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import TauCeti.LinearAlgebra.Dimension.DirectSum
import scripts.DocRoles

set_option doc.verso true

/-!
# The centralizer of the raising element of an $`sl_2` triple

Let $`t` of type {forward_lean}`IsSl2Triple h e f` be an $`sl_2` triple in a Lie algebra $`L` over a
field $`K` of characteristic zero, and let $`M` be a finite-dimensional $`L`-module. Write $`M(\mu)`
for the $`\mu`-eigenspace of $`h`. This file describes the kernel of the raising operator $`e`
through the grading of $`M` by $`h`.

* The kernel of $`e` is spanned by the vectors it contains of weight $`n`, $`n : \mathbb{N}`
  ({name}`IsSl2Triple.ker_toEnd_e_eq_iSup_inf_eigenspace`, in
  {module}`TauCeti.Algebra.Lie.Sl2.EigenspaceMap`).
* Its weight-$`n` part has dimension $`\dim M(n) - \dim M(n + 2)`, because $`e` maps $`M(n)` onto
  $`M(n + 2)`
  ({forward}`IsSl2Triple.finrank_ker_toEnd_e_inf_eigenspace_add_finrank_eigenspace_add_two`).
  Summing over $`n` telescopes, so $`\dim \ker e = \dim M(0) + \dim M(1)`
  ({forward}`IsSl2Triple.finrank_ker_toEnd_e_eq_finrank_eigenspace_zero_add_finrank_eigenspace_one`).
* A vector killed by $`h` and by $`e` is killed by $`f`
  ({forward}`IsSl2Triple.ker_toEnd_h_inf_ker_toEnd_e_le_ker_toEnd_f`): its image under $`f` would be
  a vector of weight $`-2` killed by $`e`. So the weight-zero part of the kernel of $`e` consists of
  the invariants of the triple, and the kernel of $`e` is the sum of these invariants and of its
  part of positive weight ({forward}`IsSl2Triple.ker_toEnd_e_eq_sup`).

In a decomposition of $`M` into irreducible modules $`V(n)`, the kernel of $`e` is spanned by the
highest weight vectors, one for each summand, and a summand has a weight $`0` or a weight $`1`
according to the parity of $`n`. The proofs here use no such decomposition.

For the adjoint module $`M = \mathfrak{g}`, write $`\mathfrak{g}(j)` for the eigenspaces of
$`\operatorname{ad}(h)`. The specializations with $`M := \mathfrak{g}` say that the centralizer
$`\mathfrak{g}^e = \ker(ad(e))` lies in the sum of the $`\mathfrak{g}(n)` with $`n : \mathbb{N}`,
that $`\dim \mathfrak{g}^e = \dim \mathfrak{g}(0) + \dim \mathfrak{g}(1)`, and that
$`\mathfrak{g}^e` is the sum of the centralizer
$`\mathfrak{g}^h \cap \mathfrak{g}^e \cap \mathfrak{g}^f` of the whole triple, which is its
grade-zero part, and of its part of positive grade. Consequently
$`\dim [\mathfrak{g}, e] = \dim \mathfrak{g} - \dim \mathfrak{g}(0) - \dim \mathfrak{g}(1)`
({forward}`IsSl2Triple.finrank_range_ad_e_add_finrank_eigenspace_zero_add_finrank_eigenspace_one`).

These are subspace and rank identities in $`\mathfrak{g}`. If moreover $`\mathfrak{g}` is the Lie
algebra of a connected reductive algebraic group $`G` over an algebraically closed field of
characteristic zero, the sum of the $`\mathfrak{g}(n)` with $`n : \mathbb{N}` is the Lie algebra of
the parabolic subgroup of $`G` attached to the triple, $`[\mathfrak{g}, e]` is the tangent space at
$`e` to the orbit $`G \cdot e`, and the decomposition of $`\mathfrak{g}^e` is the Lie algebra
counterpart of writing the centralizer of $`e` in $`G` as the centralizer of the triple times a
unipotent normal subgroup. None of these group-level statements is formalized here.

The statement that a vector killed by $`h` and $`e` is killed by $`f` needs no field: it holds in a
Noetherian torsion-free module over a domain of characteristic zero.

## Main results

* {forward}`IsSl2Triple.finrank_ker_toEnd_e_eq_finrank_eigenspace_zero_add_finrank_eigenspace_one`:
  $`\dim \ker e = \dim M(0) + \dim M(1)`.
* {forward}`IsSl2Triple.ker_toEnd_h_inf_ker_toEnd_e_le_ker_toEnd_f`: a vector killed by $`h` and
  $`e` is killed by $`f`.
* {forward}`IsSl2Triple.ker_toEnd_e_eq_sup` and {forward}`IsSl2Triple.finrank_ker_toEnd_e_eq_add`:
  the kernel of $`e` is the direct sum of the invariants of the triple and of its part of positive
  weight.
* {forward}`IsSl2Triple.finrank_range_ad_e_add_finrank_eigenspace_zero_add_finrank_eigenspace_one`:
  $`\dim [\mathfrak{g}, e] + \dim \mathfrak{g}(0) + \dim \mathfrak{g}(1) = \dim \mathfrak{g}`.

## References

* D. H. Collingwood and W. M. McGovern, _Nilpotent Orbits in Semisimple Lie Algebras_, Van
  Nostrand Reinhold, 1993, §3.4 and §3.7.
-/

public section

open LieModule LieAlgebra Module

namespace IsSl2Triple

/-! ### The invariants of the triple -/

section Domain

variable {K L M : Type*} [CommRing K] [IsDomain K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
  [IsNoetherian K M] [IsTorsionFree K M] {h e f : L}

/-- *A vector killed by {lean}`h` and {lean}`e` is killed by {lean}`f`.* This holds in a Noetherian
torsion-free module over a domain of characteristic zero. So the vectors of weight zero killed by
{lean}`e` are exactly the invariants of the triple. -/
theorem ker_toEnd_h_inf_ker_toEnd_e_le_ker_toEnd_f (t : IsSl2Triple h e f) :
    LinearMap.ker (toEnd K L M h) ⊓ LinearMap.ker (toEnd K L M e) ≤
      LinearMap.ker (toEnd K L M f) := by
  intro m hm
  obtain ⟨hh, he⟩ := Submodule.mem_inf.1 hm
  rw [LinearMap.mem_ker, toEnd_apply_apply] at hh he
  have hm : m ∈ (toEnd K L M h).eigenspace 0 := by simpa using hh
  have hfm : ⁅f, m⁆ ∈ (toEnd K L M h).eigenspace (0 - 2) :=
    t.isSl2TripleOrZero.lie_mem_eigenspace_sub_two hm
  have hefm : ⁅f, m⁆ ∈ LinearMap.ker (toEnd K L M e) := by
    rw [LinearMap.mem_ker, toEnd_apply_apply, leibniz_lie, t.lie_e_f, hh, he, lie_zero, add_zero]
  refine Submodule.disjoint_def.1 (t.disjoint_ker_toEnd_e_eigenspace (μ := 0 - 2) fun n hn ↦ ?_)
    _ hefm hfm
  have : (n : ℤ) = -2 := by exact_mod_cast hn.symm.trans (zero_sub (2 : K))
  omega

end Domain

/-! ### The weights of $`h` on the kernel of the raising operator -/

section Field

variable {K L M : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M] [FiniteDimensional K M]
  {h e f : L}

/-- *The weight-{lean}`μ` part of the kernel of {lean}`e`.* When {lean}`e` maps $`M(\mu)` onto
$`M(\mu + 2)`, which is the case unless $`\mu + 2` is of the form $`-n` with $`n : \mathbb{N}`, the
vectors of weight {lean}`μ` killed by {lean}`e` form a subspace of dimension
$`\dim M(\mu) - \dim M(\mu + 2)`. -/
theorem finrank_ker_toEnd_e_inf_eigenspace_add_finrank_eigenspace_add_two
    (t : IsSl2Triple h e f) {μ : K} (hμ : ∀ n : ℕ, μ + 2 ≠ -n) :
    finrank K (LinearMap.ker (toEnd K L M e) ⊓ (toEnd K L M h).eigenspace μ : Submodule K M) +
        finrank K ((toEnd K L M h).eigenspace (μ + 2)) =
      finrank K ((toEnd K L M h).eigenspace μ) := by
  set p := (toEnd K L M h).eigenspace μ
  have hrange : LinearMap.range ((toEnd K L M e).domRestrict p) =
      (toEnd K L M h).eigenspace (μ + 2) := by
    rw [LinearMap.range_domRestrict, t.map_toEnd_e_eigenspace hμ]
  have hker : finrank K (LinearMap.ker ((toEnd K L M e).domRestrict p)) =
      finrank K (LinearMap.ker (toEnd K L M e) ⊓ p : Submodule K M) := by
    rw [LinearMap.ker_domRestrict, ← Submodule.finrank_map_subtype_eq,
      Submodule.map_comap_subtype, inf_comm]
  rw [← hker, ← hrange, add_comm]
  exact LinearMap.finrank_range_add_finrank_ker _

/-- *The dimension of the kernel of the raising operator.* For an $`sl_2` triple $`(h, e, f)` acting
on a finite-dimensional module {lean}`M` over a field of characteristic zero,
$`\dim \ker e = \dim M(0) + \dim M(1)`. In a decomposition of {lean}`M` into irreducible modules
both sides count the summands. -/
theorem finrank_ker_toEnd_e_eq_finrank_eigenspace_zero_add_finrank_eigenspace_one
    (t : IsSl2Triple h e f) :
    finrank K (LinearMap.ker (toEnd K L M e)) =
      finrank K ((toEnd K L M h).eigenspace 0) + finrank K ((toEnd K L M h).eigenspace 1) := by
  -- Only finitely many natural numbers are weights of `h`; let `N` exceed them all.
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ n, N ≤ n → (toEnd K L M h).eigenspace (n : K) = ⊥ := by
    obtain ⟨N, hN⟩ := ((toEnd K L M h).finite_hasEigenvalue.preimage
      (Nat.cast_injective (R := K)).injOn).bddAbove
    refine ⟨N + 1, fun n hn ↦ ?_⟩
    by_contra hne
    have : n ≤ N := hN (Module.End.hasEigenvalue_iff.2 hne)
    omega
  set d : ℕ → ℕ := fun n ↦ finrank K ((toEnd K L M h).eigenspace (n : K))
  set k : ℕ → Submodule K M :=
    fun n ↦ LinearMap.ker (toEnd K L M e) ⊓ (toEnd K L M h).eigenspace (n : K)
  -- Only the weights below `N` contribute to the kernel.
  have hker : LinearMap.ker (toEnd K L M e) = ⨆ n : Fin N, k n := by
    refine (t.ker_toEnd_e_eq_iSup_inf_eigenspace).trans (le_antisymm (iSup_le fun n ↦ ?_)
      (iSup_le fun n ↦ le_iSup k (n : ℕ)))
    by_cases hn : n < N
    · exact le_iSup_of_le ⟨n, hn⟩ le_rfl
    · simp [k, hN n (not_lt.1 hn)]
  have hindep : iSupIndep fun n : Fin N ↦ k n :=
    (((toEnd K L M h).eigenspaces_iSupIndep.comp
      (Nat.cast_injective.comp Fin.val_injective)).mono fun _ ↦ inf_le_right)
  -- On weight `n`, the raising operator is onto weight `n + 2`.
  have hstep (n : ℕ) : finrank K (k n) + d (n + 2) = d n := by
    have := t.finrank_ker_toEnd_e_inf_eigenspace_add_finrank_eigenspace_add_two (M := M)
      (μ := (n : K)) fun m hm ↦ by
        have : ((n + 2 : ℕ) : ℤ) = -m := by exact_mod_cast hm
        omega
    rwa [← Nat.cast_two, ← Nat.cast_add] at this
  have hsum :
      finrank K (LinearMap.ker (toEnd K L M e)) = ∑ n ∈ Finset.range N, finrank K (k n) := by
    rw [hker, TauCeti.finrank_iSup_eq_sum_finrank_of_iSupIndep hindep,
      Finset.sum_range (fun n ↦ finrank K (k n))]
  -- Telescope `∑ₙ (d n - d (n + 2))` over `n < N`, using `d N = d (N + 1) = 0`.
  have htel : ∑ n ∈ Finset.range N, finrank K (k n) + ∑ n ∈ Finset.range N, d (n + 2) =
      ∑ n ∈ Finset.range N, d n := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ ↦ hstep n
  have hshift : ∑ n ∈ Finset.range (N + 2), d n = ∑ n ∈ Finset.range N, d (n + 2) + d 1 + d 0 := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have htop : ∑ n ∈ Finset.range (N + 2), d n = ∑ n ∈ Finset.range N, d n := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    simp only [d]
    rw [hN N le_rfl, hN (N + 1) (Nat.le_succ N)]
    simp
  have h0 : d 0 = finrank K ((toEnd K L M h).eigenspace 0) := by
    simp only [d]
    rw [Nat.cast_zero]
  have h1 : d 1 = finrank K ((toEnd K L M h).eigenspace 1) := by
    simp only [d]
    rw [Nat.cast_one]
  omega

/-- *The kernel of {lean}`e` is spanned by invariants and positive weights.* The kernel of the
raising operator is the sum of the vectors killed by the whole triple, which form its weight-zero
part, and of its part of positive weight. -/
theorem ker_toEnd_e_eq_sup (t : IsSl2Triple h e f) :
    LinearMap.ker (toEnd K L M e) =
      (LinearMap.ker (toEnd K L M h) ⊓ LinearMap.ker (toEnd K L M e) ⊓
          LinearMap.ker (toEnd K L M f)) ⊔
        LinearMap.ker (toEnd K L M e) ⊓ ⨆ n : ℕ, (toEnd K L M h).eigenspace ((n + 1 : ℕ) : K) := by
  have hker := t.ker_toEnd_e_eq_iSup_inf_eigenspace (K := K) (M := M)
  rw [← sup_iSup_nat_succ] at hker
  refine le_antisymm (hker.le.trans (sup_le_sup (fun m hm ↦ ?_) (iSup_le fun n ↦ ?_)))
    (sup_le (inf_le_left.trans inf_le_right) inf_le_left)
  · obtain ⟨hme, hmh⟩ := Submodule.mem_inf.1 hm
    have hmh' : m ∈ LinearMap.ker (toEnd K L M h) := by simpa using hmh
    exact ⟨⟨hmh', hme⟩, t.ker_toEnd_h_inf_ker_toEnd_e_le_ker_toEnd_f ⟨hmh', hme⟩⟩
  · exact inf_le_inf_left _ (le_iSup (fun n : ℕ ↦ (toEnd K L M h).eigenspace ((n + 1 : ℕ) : K)) n)

/-- *The dimension of the kernel of {lean}`e`, split by weight.* The invariants of the triple and
the part of positive weight of the kernel of the raising operator meet trivially, so their
dimensions add up to $`\dim \ker e`. -/
theorem finrank_ker_toEnd_e_eq_add (t : IsSl2Triple h e f) :
    finrank K (LinearMap.ker (toEnd K L M e)) =
      finrank K ↥(LinearMap.ker (toEnd K L M h) ⊓ LinearMap.ker (toEnd K L M e) ⊓
          LinearMap.ker (toEnd K L M f)) +
        finrank K ↥(LinearMap.ker (toEnd K L M e) ⊓
          ⨆ n : ℕ, (toEnd K L M h).eigenspace ((n + 1 : ℕ) : K)) := by
  -- The invariants have weight `0`, which is independent of the positive weights.
  have hdisj : Disjoint (LinearMap.ker (toEnd K L M h) ⊓ LinearMap.ker (toEnd K L M e) ⊓
      LinearMap.ker (toEnd K L M f)) (LinearMap.ker (toEnd K L M e) ⊓
        ⨆ n : ℕ, (toEnd K L M h).eigenspace ((n + 1 : ℕ) : K)) := by
    refine Disjoint.mono (inf_le_left.trans inf_le_left) inf_le_right ?_
    rw [← Module.End.eigenspace_zero]
    refine (Module.End.eigenspaces_iSupIndep (toEnd K L M h) 0).mono_right (iSup_le fun n ↦ ?_)
    exact le_iSup₂_of_le ((n + 1 : ℕ) : K) (Nat.cast_ne_zero.mpr n.succ_ne_zero) le_rfl
  rw [← Submodule.finrank_sup_add_finrank_inf_eq, hdisj.eq_bot, finrank_bot, add_zero,
    ← t.ker_toEnd_e_eq_sup]

/-! ### The adjoint action -/

variable [FiniteDimensional K L]

/-- *The rank of {forward_lean}`ad e`.* For an $`sl_2` triple $`(h, e, f)` in a finite-dimensional
Lie algebra $`\mathfrak{g}` over a field of characteristic zero, the range $`[\mathfrak{g}, e]` of
{forward_lean}`ad e` has dimension
$`\dim \mathfrak{g} - \dim \mathfrak{g}(0) - \dim \mathfrak{g}(1)`, where $`\mathfrak{g}(j)` is the
$`j`-eigenspace of {forward_lean}`ad h`. When $`\mathfrak{g}` is the Lie algebra of a connected
reductive algebraic group $`G`, this range is the tangent space at {lean}`e` to the orbit
$`G \cdot e`, so the formula computes the dimension of that orbit; that interpretation is not
formalized here. -/
theorem finrank_range_ad_e_add_finrank_eigenspace_zero_add_finrank_eigenspace_one
    (t : IsSl2Triple h e f) :
    finrank K (LinearMap.range (ad K L e)) + finrank K ((ad K L h).eigenspace 0) +
        finrank K ((ad K L h).eigenspace 1) = finrank K L := by
  -- `ad K L` is by definition the action `toEnd K L L` of `L` on itself.
  have hker : finrank K (LinearMap.ker (ad K L e)) =
      finrank K ((ad K L h).eigenspace 0) + finrank K ((ad K L h).eigenspace 1) :=
    t.finrank_ker_toEnd_e_eq_finrank_eigenspace_zero_add_finrank_eigenspace_one (M := L)
  rw [add_assoc, ← hker]
  exact LinearMap.finrank_range_add_finrank_ker _

end Field

end IsSl2Triple
