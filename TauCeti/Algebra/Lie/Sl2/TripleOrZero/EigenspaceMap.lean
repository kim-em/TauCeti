/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Sl2.EigenspaceMap
public import TauCeti.Algebra.Lie.Sl2.TripleOrZero.Basic
public import TauCeti.LinearAlgebra.Eigenspace.ZeroEndomorphism
import TauCeti.Algebra.Lie.Sl2.Centralizer
import TauCeti.Algebra.Lie.Sl2.Lefschetz
import TauCeti.Algebra.Lie.Sl2.RangeKer
import TauCeti.Algebra.Lie.Sl2.Spectrum
import scripts.DocRoles

set_option doc.verso true

/-!
# The raising and lowering operators of a zero-inclusive triple between eigenspaces

Let $`t`, a proof of {name}`TauCeti.IsSl2TripleOrZero` for $`h`, $`e`, $`f`, be a zero-inclusive
$`sl_2` triple in a Lie algebra $`L` over a field $`K` of characteristic zero, and let $`M` be a
finite-dimensional $`L`-module, with $`M_{\mu}` the $`\mu`-eigenspace of $`h`. For an $`sl_2`
triple, {module}`TauCeti.Algebra.Lie.Sl2.EigenspaceMap` shows that $`e` maps $`M_{\mu}` onto
$`M_{\mu + 2}` unless $`\mu + 2 = -n` with $`n : \mathbb{N}`, and injectively unless $`\mu = n`;
dually for $`f`. This file extends these statements, the gradings of the kernels of $`e` and $`f` by
weight, and the uniqueness of the third element of a triple given the other two, to zero-inclusive
triples. For the zero triple they hold because $`h = e = f = 0`: then $`M = M_0`, every other
eigenspace vanishes, and $`e` and $`f` act by zero.

Specialised to integer weights $`j`, $`e` maps $`M_j` onto $`M_{j + 2}` for $`j \ge -1` and
injectively for $`j \le -1`, dually $`f` maps $`M_j` onto $`M_{j - 2}` for $`j \le 1` and
injectively for $`j \ge 1`, and in the adjoint grading $`[e, L(0)] = L(2)`. These are the statements
about the grading of a triple used in comparing two triples with the same neutral element: the
lowering element is determined by the other two, and the raising element is reached from any other
choice by the centraliser of $`h`, whose orbit map at $`e` has differential $`x \mapsto [x, e]` from
$`L(0)` onto $`L(2)`.

For $`n : \mathbb{N}`, the powers $`e^n` and $`f^n` are bijections between $`M_{-n}` and $`M_n` (the
hard Lefschetz property of {module}`TauCeti.Algebra.Lie.Sl2.Lefschetz`), and $`M_n` is spanned by
its primitive vectors, those killed by $`e`, together with $`f M_{n+2}`. These results feed the
nondegeneracy of the form on primitive vectors in
{module -checked}`TauCeti.Algebra.Lie.Sl2.TripleOrZero.InvariantForm`.

## Main results

* {forward}`TauCeti.IsSl2TripleOrZero.disjoint_ker_toEnd_e_eigenspace` and
  {forward}`TauCeti.IsSl2TripleOrZero.disjoint_ker_toEnd_f_eigenspace`: injectivity of $`e` and $`f`
  on the eigenspaces of $`h`.
* {forward}`TauCeti.IsSl2TripleOrZero.f_eq_of_isSl2TripleOrZero` and
  {forward}`TauCeti.IsSl2TripleOrZero.e_eq_of_isSl2TripleOrZero`: two elements of a zero-inclusive
  triple, one of them the neutral element, determine the third.
* {forward}`TauCeti.IsSl2TripleOrZero.map_toEnd_e_eigenspace` and
  {forward}`TauCeti.IsSl2TripleOrZero.map_toEnd_f_eigenspace`: surjectivity of $`e` and $`f` between
  eigenspaces.
* {forward}`TauCeti.IsSl2TripleOrZero.map_toEnd_e_eigenspace_intCast` and
  {forward}`TauCeti.IsSl2TripleOrZero.disjoint_ker_toEnd_e_eigenspace_intCast`: at integer weights,
  $`e` maps $`M_j` onto $`M_{j + 2}` for $`j \ge -1`, and injectively for $`j \le -1`.
* {forward}`TauCeti.IsSl2TripleOrZero.map_toEnd_f_eigenspace_intCast` and
  {forward}`TauCeti.IsSl2TripleOrZero.disjoint_ker_toEnd_f_eigenspace_intCast`: dually, $`f` maps
  $`M_j` onto $`M_{j - 2}` for $`j \le 1`, and injectively for $`j \ge 1`.
* {forward}`TauCeti.IsSl2TripleOrZero.map_ad_e_eigenspace_zero`: $`[e, L(0)] = L(2)` in the adjoint
  grading.
* {forward}`TauCeti.IsSl2TripleOrZero.isCompl_range_toEnd_e_ker_toEnd_f`:
  $`M = e \cdot M \oplus \ker f`.
* {forward}`TauCeti.IsSl2TripleOrZero.bijOn_toEnd_e_pow_eigenspace_neg` and
  {forward}`TauCeti.IsSl2TripleOrZero.bijOn_toEnd_f_pow_eigenspace`: $`e^n` maps $`M_{-n}`
  bijectively onto $`M_n`, and $`f^n` maps $`M_n` bijectively onto $`M_{-n}`.
* {forward}`TauCeti.IsSl2TripleOrZero.finrank_ker_toEnd_e_inf_eigenspace_add_finrank_eigenspace_add_two`,
  {forward}`TauCeti.IsSl2TripleOrZero.toEnd_f_pow_succ_apply_eq_zero` and
  {forward}`TauCeti.IsSl2TripleOrZero.eigenspace_eq_ker_toEnd_e_inf_eigenspace_sup_map_toEnd_f`: the
  primitive vectors of weight $`n : \mathbb{N}`, those of $`M_n` killed by $`e`, form a subspace of
  dimension $`\dim M_n - \dim M_{n+2}`, are killed by $`f^{n+1}`, and together with $`f M_{n+2}`
  span $`M_n`.
* {forward}`TauCeti.IsSl2TripleOrZero.ker_toEnd_e_eq_iSup_inf_eigenspace` and
  {forward}`TauCeti.IsSl2TripleOrZero.ker_toEnd_f_eq_iSup_inf_eigenspace`: the kernel of $`e` is
  spanned by its vectors of weight $`n : \mathbb{N}`, and the kernel of $`f` by its vectors of
  weight $`-n`.

## References

* D. Ciubotaru and M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, §2.1, for the zero-inclusive convention.
* W. A. de Graaf, _Computing with nilpotent orbits in simple Lie algebras of exceptional type_,
  LMS J. Comput. Math. 11 (2008), §3, Lemmas 2–3.
-/

public section

open LieModule LieAlgebra Module

namespace TauCeti

namespace IsSl2TripleOrZero

/-! ### Injectivity -/

section Domain

variable {K L M : Type*} [CommRing K] [IsDomain K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
  [IsNoetherian K M] [IsTorsionFree K M] {h e f : L} {μ : K}

/-- *The raising operator is injective on the eigenspaces at weights outside $`\mathbb{N}`.* For the
zero triple these eigenspaces vanish. -/
theorem disjoint_ker_toEnd_e_eigenspace (t : IsSl2TripleOrZero h e f) (hμ : ∀ n : ℕ, μ ≠ n) :
    Disjoint (LinearMap.ker (toEnd K L M e)) ((toEnd K L M h).eigenspace μ) := by
  rcases eq_or_ne h 0 with rfl | hh
  · rw [map_zero, End.zero_eigenspace_eq_bot (by simpa using hμ 0)]
    exact disjoint_bot_right
  · exact (t.isSl2Triple hh).disjoint_ker_toEnd_e_eigenspace hμ

/-- *The lowering operator is injective on the eigenspaces at weights outside $`-\mathbb{N}`.* For
the zero triple these eigenspaces vanish. -/
theorem disjoint_ker_toEnd_f_eigenspace (t : IsSl2TripleOrZero h e f) (hμ : ∀ n : ℕ, μ ≠ -n) :
    Disjoint (LinearMap.ker (toEnd K L M f)) ((toEnd K L M h).eigenspace μ) := by
  rcases eq_or_ne h 0 with rfl | hh
  · rw [map_zero, End.zero_eigenspace_eq_bot (by simpa using hμ 0)]
    exact disjoint_bot_right
  · exact (t.isSl2Triple hh).disjoint_ker_toEnd_f_eigenspace hμ

/-- *Injectivity of the raising operator at negative integer weights.* For $`j \le -1`, {lean}`e` is
injective on the eigenspace of {lean}`h` at {lean}`j`. -/
theorem disjoint_ker_toEnd_e_eigenspace_intCast (t : IsSl2TripleOrZero h e f) {j : ℤ}
    (hj : j ≤ -1) : Disjoint (LinearMap.ker (toEnd K L M e)) ((toEnd K L M h).eigenspace (j : K)) :=
  t.disjoint_ker_toEnd_e_eigenspace fun n hn ↦ by
    have : j = n := by exact_mod_cast hn
    omega

/-- *Injectivity of the lowering operator at positive integer weights.* For $`1 \le j`, {lean}`f` is
injective on the eigenspace of {lean}`h` at {lean}`j`. -/
theorem disjoint_ker_toEnd_f_eigenspace_intCast (t : IsSl2TripleOrZero h e f) {j : ℤ}
    (hj : 1 ≤ j) : Disjoint (LinearMap.ker (toEnd K L M f)) ((toEnd K L M h).eigenspace (j : K)) :=
  t.disjoint_ker_toEnd_f_eigenspace fun n hn ↦ by
    rw [← Int.cast_natCast, ← Int.cast_neg, Int.cast_inj] at hn
    omega

end Domain

section Uniqueness

variable (K : Type*) [CommRing K] [IsDomain K] [CharZero K] {L : Type*} [LieRing L]
  [LieAlgebra K L] [IsNoetherian K L] [IsTorsionFree K L]

include K in
/-- *The neutral and raising elements of a zero-inclusive triple determine the lowering element.* In
a Noetherian torsion-free Lie algebra over a domain {lean}`K` of characteristic zero, any two
zero-inclusive triples $`(h, e, f)` and $`(h, e, f')` satisfy $`f = f'`. -/
theorem f_eq_of_isSl2TripleOrZero {h e f f' : L} (t : IsSl2TripleOrZero h e f)
    (t' : IsSl2TripleOrZero h e f') : f = f' := by
  have := HasUniqueDiv.of_isTorsionFree K L
  rcases eq_or_ne h 0 with rfl | hh
  · rw [t.f_eq_zero_iff.mpr rfl, t'.f_eq_zero_iff.mpr rfl]
  · exact (t.isSl2Triple hh).f_eq_of_isSl2Triple K (t'.isSl2Triple hh)

include K in
/-- *The neutral and lowering elements of a zero-inclusive triple determine the raising element.* In
a Noetherian torsion-free Lie algebra over a domain {lean}`K` of characteristic zero, any two
zero-inclusive triples $`(h, e, f)` and $`(h, e', f)` satisfy $`e = e'`. -/
theorem e_eq_of_isSl2TripleOrZero {h e e' f : L} (t : IsSl2TripleOrZero h e f)
    (t' : IsSl2TripleOrZero h e' f) : e = e' :=
  f_eq_of_isSl2TripleOrZero K t.symm t'.symm

end Uniqueness

/-! ### Surjectivity -/

section Field

variable {K L M : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M] [FiniteDimensional K M]
  {h e f : L} {μ : K}

/-- *The raising operator maps $`M_{\mu}` onto $`M_{\mu + 2}`* unless $`\mu + 2` is of the form
$`-n` with $`n : \mathbb{N}`. For the zero triple both sides vanish, as $`\mu + 2 \ne 0` and
$`e = 0`. -/
theorem map_toEnd_e_eigenspace (t : IsSl2TripleOrZero h e f) (hμ : ∀ n : ℕ, μ + 2 ≠ -n) :
    ((toEnd K L M h).eigenspace μ).map (toEnd K L M e) = (toEnd K L M h).eigenspace (μ + 2) := by
  have := HasUniqueDiv.of_isTorsionFree K L
  rcases eq_or_ne h 0 with rfl | hh
  · rw [map_zero, End.zero_eigenspace_eq_bot (μ := μ + 2) (by simpa using hμ 0),
      t.e_eq_zero_iff.mpr rfl, map_zero, Submodule.map_zero]
  · exact (t.isSl2Triple hh).map_toEnd_e_eigenspace hμ

/-- *The lowering operator maps $`M_{\mu}` onto $`M_{\mu - 2}`* unless $`\mu - 2` is a natural
number. For the zero triple both sides vanish, as $`\mu - 2 \ne 0` and $`f = 0`. -/
theorem map_toEnd_f_eigenspace (t : IsSl2TripleOrZero h e f) (hμ : ∀ n : ℕ, μ - 2 ≠ n) :
    ((toEnd K L M h).eigenspace μ).map (toEnd K L M f) = (toEnd K L M h).eigenspace (μ - 2) := by
  have := HasUniqueDiv.of_isTorsionFree K L
  rcases eq_or_ne h 0 with rfl | hh
  · rw [map_zero, End.zero_eigenspace_eq_bot (μ := μ - 2) (by simpa using hμ 0),
      t.f_eq_zero_iff.mpr rfl, map_zero, Submodule.map_zero]
  · exact (t.isSl2Triple hh).map_toEnd_f_eigenspace hμ

/-- *Surjectivity of the raising operator at integer weights $`j \ge -1`.* For $`j \ge -1`,
{lean}`e` maps the eigenspace of {lean}`h` at {lean}`j` onto the eigenspace at $`j + 2`. -/
theorem map_toEnd_e_eigenspace_intCast (t : IsSl2TripleOrZero h e f) {j : ℤ} (hj : -1 ≤ j) :
    ((toEnd K L M h).eigenspace (j : K)).map (toEnd K L M e) =
      (toEnd K L M h).eigenspace ((j + 2 : ℤ) : K) := by
  rw [Int.cast_add, Int.cast_ofNat]
  refine t.map_toEnd_e_eigenspace fun n hn ↦ ?_
  have : j + 2 = -n := by exact_mod_cast hn
  omega

/-- *Surjectivity of the lowering operator at integer weights $`j \le 1`.* For $`j \le 1`, {lean}`f`
maps the eigenspace of {lean}`h` at {lean}`j` onto the eigenspace at $`j - 2`. -/
theorem map_toEnd_f_eigenspace_intCast (t : IsSl2TripleOrZero h e f) {j : ℤ} (hj : j ≤ 1) :
    ((toEnd K L M h).eigenspace (j : K)).map (toEnd K L M f) =
      (toEnd K L M h).eigenspace ((j - 2 : ℤ) : K) := by
  rw [Int.cast_sub, Int.cast_ofNat]
  refine t.map_toEnd_f_eigenspace fun n hn ↦ ?_
  have : j - 2 = n := by exact_mod_cast hn
  omega

/-- *The kernel of the lowering operator is graded by $`-\mathbb{N}`.* The kernel of {lean}`f` is
spanned by the vectors it contains of weight $`-n` for {lean}`h`, $`n : \mathbb{N}`. For the zero
triple the kernel is everything and is the eigenspace at $`0`. -/
theorem ker_toEnd_f_eq_iSup_inf_eigenspace (t : IsSl2TripleOrZero h e f) :
    LinearMap.ker (toEnd K L M f) =
      ⨆ n : ℕ, LinearMap.ker (toEnd K L M f) ⊓ (toEnd K L M h).eigenspace (-(n : K)) := by
  have := HasUniqueDiv.of_isTorsionFree K L
  rcases eq_or_ne h 0 with rfl | hh
  · refine le_antisymm (le_iSup_of_le 0 ?_) (iSup_le fun _ ↦ inf_le_left)
    simp [t.f_eq_zero_iff.mpr rfl]
  · exact (t.isSl2Triple hh).ker_toEnd_f_eq_iSup_inf_eigenspace

/-- *The kernel of the raising operator is graded by $`\mathbb{N}`.* The kernel of {lean}`e` is
spanned by the vectors it contains of weight $`n` for {lean}`h`, $`n : \mathbb{N}`; it is
{name}`TauCeti.IsSl2TripleOrZero.ker_toEnd_f_eq_iSup_inf_eigenspace` for the triple $`(-h, f, e)`.
-/
theorem ker_toEnd_e_eq_iSup_inf_eigenspace (t : IsSl2TripleOrZero h e f) :
    LinearMap.ker (toEnd K L M e) =
      ⨆ n : ℕ, LinearMap.ker (toEnd K L M e) ⊓ (toEnd K L M h).eigenspace (n : K) := by
  simpa using t.symm.ker_toEnd_f_eq_iSup_inf_eigenspace (K := K) (M := M)

/-! ### Primitive vectors -/

/-- *$`M = e \cdot M \oplus \ker f`.* For a zero-inclusive triple $`(h, e, f)` acting on a
finite-dimensional module, the range of the raising operator and the kernel of the lowering
operator are complementary. For the zero triple the range is $`0` and the kernel is everything. -/
theorem isCompl_range_toEnd_e_ker_toEnd_f (t : IsSl2TripleOrZero h e f) :
    IsCompl (LinearMap.range (toEnd K L M e)) (LinearMap.ker (toEnd K L M f)) := by
  have := HasUniqueDiv.of_isTorsionFree K L
  rcases eq_or_ne h 0 with rfl | hh
  · rw [t.e_eq_zero_iff.mpr rfl, t.f_eq_zero_iff.mpr rfl, map_zero, LinearMap.range_zero,
      LinearMap.ker_zero]
    exact isCompl_bot_top
  · exact (t.isSl2Triple hh).isCompl_range_toEnd_e_ker_toEnd_f

/-- *The dimension of the primitive vectors of weight {lean}`μ`.* When {lean}`e` maps $`M_{\mu}`
onto $`M_{\mu + 2}`, which is the case unless $`\mu + 2` is of the form $`-n` with
$`n : \mathbb{N}`, the vectors of weight {lean}`μ` killed by {lean}`e` form a subspace of dimension
$`\dim M_{\mu} - \dim M_{\mu + 2}`. For the zero triple the kernel of {lean}`e` is everything and
$`M_{\mu + 2}` vanishes. -/
theorem finrank_ker_toEnd_e_inf_eigenspace_add_finrank_eigenspace_add_two
    (t : IsSl2TripleOrZero h e f) (hμ : ∀ n : ℕ, μ + 2 ≠ -n) :
    finrank K (LinearMap.ker (toEnd K L M e) ⊓ (toEnd K L M h).eigenspace μ : Submodule K M) +
        finrank K ((toEnd K L M h).eigenspace (μ + 2)) =
      finrank K ((toEnd K L M h).eigenspace μ) := by
  have := HasUniqueDiv.of_isTorsionFree K L
  rcases eq_or_ne h 0 with rfl | hh
  · rw [t.e_eq_zero_iff.mpr rfl, map_zero, LinearMap.ker_zero, top_inf_eq,
      End.zero_eigenspace_eq_bot (μ := μ + 2) (by simpa using hμ 0), finrank_bot, add_zero]
  · exact (t.isSl2Triple hh).finrank_ker_toEnd_e_inf_eigenspace_add_finrank_eigenspace_add_two hμ

/-- At a natural weight {lean}`n`, the dimension of the primitive vectors plus the dimension of
$`M_{n + 2}` is the dimension of $`M_n`: the raising operator is surjective at these weights. -/
theorem finrank_ker_toEnd_e_inf_eigenspace_add_finrank_eigenspace_add_two_natCast
    (t : IsSl2TripleOrZero h e f) (n : ℕ) :
    finrank K
        (LinearMap.ker (toEnd K L M e) ⊓ (toEnd K L M h).eigenspace (n : K) : Submodule K M) +
        finrank K ((toEnd K L M h).eigenspace ((n : K) + 2)) =
      finrank K ((toEnd K L M h).eigenspace (n : K)) := by
  apply t.finrank_ker_toEnd_e_inf_eigenspace_add_finrank_eigenspace_add_two
  intro m hm
  have : ((n + 2 + m : ℕ) : K) = 0 := by push_cast; linear_combination hm
  simp only [Nat.cast_eq_zero] at this
  omega

/-- *A primitive vector of weight {lean}`n` is killed by $`f^{n + 1}`.* A vector of weight
$`n : \mathbb{N}` killed by {lean}`e` generates a copy of $`V(n)`, of which $`f^n` reaches the
lowest weight vector. -/
theorem toEnd_f_pow_succ_apply_eq_zero (t : IsSl2TripleOrZero h e f) {n : ℕ} {u : M}
    (hu : u ∈ LinearMap.ker (toEnd K L M e) ⊓ (toEnd K L M h).eigenspace (n : K)) :
    (toEnd K L M f ^ (n + 1)) u = 0 := by
  have := HasUniqueDiv.of_isTorsionFree K L
  obtain ⟨hue, hun⟩ := Submodule.mem_inf.mp hu
  rcases eq_or_ne h 0 with rfl | hh
  · rw [t.f_eq_zero_iff.mpr rfl, map_zero, zero_pow n.succ_ne_zero, LinearMap.zero_apply]
  rcases eq_or_ne u 0 with rfl | hu0
  · exact map_zero _
  rw [LinearMap.mem_ker, toEnd_apply_apply] at hue
  rw [End.mem_eigenspace_iff, toEnd_apply_apply] at hun
  exact (⟨hu0, hun, hue⟩ : (t.isSl2Triple hh).HasPrimitiveVectorWith u (n : K))
    |>.pow_toEnd_f_eq_zero_of_eq_nat rfl

omit [CharZero K] [FiniteDimensional K M] in
attribute [local instance 100] LieRing.ofAssociativeRing in
/-- The operators of a zero-inclusive triple on a module satisfy the $`sl_2` relations for the ring
commutator. -/
private theorem toEnd_sl2_relations (t : IsSl2TripleOrZero h e f) :
    toEnd K L M h * toEnd K L M e - toEnd K L M e * toEnd K L M h = 2 • toEnd K L M e ∧
      toEnd K L M h * toEnd K L M f - toEnd K L M f * toEnd K L M h =
        -(2 • toEnd K L M f) ∧
      toEnd K L M e * toEnd K L M f - toEnd K L M f * toEnd K L M e = toEnd K L M h := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← Ring.lie_def, ← LieHom.map_lie, t.lie_h_e_nsmul, map_nsmul]
  · rw [← Ring.lie_def, ← LieHom.map_lie, t.lie_h_f_nsmul, map_neg, map_nsmul]
  · rw [← Ring.lie_def, ← LieHom.map_lie, t.lie_e_f]

/-- *$`e^n` maps $`M_{-n}` bijectively onto $`M_n`* for a zero-inclusive triple acting on a
finite-dimensional module ({name}`TauCeti.Sl2.bijOn_e_pow_eigenspace_neg`). -/
theorem bijOn_toEnd_e_pow_eigenspace_neg (t : IsSl2TripleOrZero h e f) (n : ℕ) :
    Set.BijOn (toEnd K L M e ^ n) ((toEnd K L M h).eigenspace (-(n : K)))
      ((toEnd K L M h).eigenspace (n : K)) :=
  have hr := t.toEnd_sl2_relations (K := K) (M := M)
  Sl2.bijOn_e_pow_eigenspace_neg hr.1 hr.2.1 hr.2.2 n

/-- *$`f^n` maps $`M_n` bijectively onto $`M_{-n}`* for a zero-inclusive triple acting on a
finite-dimensional module ({name}`TauCeti.Sl2.bijOn_f_pow_eigenspace`). -/
theorem bijOn_toEnd_f_pow_eigenspace (t : IsSl2TripleOrZero h e f) (n : ℕ) :
    Set.BijOn (toEnd K L M f ^ n) ((toEnd K L M h).eigenspace (n : K))
      ((toEnd K L M h).eigenspace (-(n : K))) :=
  have hr := t.toEnd_sl2_relations (K := K) (M := M)
  Sl2.bijOn_f_pow_eigenspace hr.1 hr.2.1 hr.2.2 n

/-- *$`M_n` is spanned by the primitive vectors of weight {lean}`n` and $`f M_{n + 2}`.* For a
zero-inclusive triple acting on a finite-dimensional module and $`n : \mathbb{N}`, the eigenspace of
{lean}`h` at {lean}`n` is the sum of its vectors killed by {lean}`e` and of the image under
{lean}`f` of the eigenspace at $`n + 2`. The two summands meet trivially, by
{name}`TauCeti.IsSl2TripleOrZero.isCompl_range_toEnd_e_ker_toEnd_f` for the triple $`(-h, f, e)`. -/
theorem eigenspace_eq_ker_toEnd_e_inf_eigenspace_sup_map_toEnd_f (t : IsSl2TripleOrZero h e f)
    (n : ℕ) :
    (toEnd K L M h).eigenspace (n : K) =
      (LinearMap.ker (toEnd K L M e) ⊓ (toEnd K L M h).eigenspace (n : K)) ⊔
        ((toEnd K L M h).eigenspace ((n : K) + 2)).map (toEnd K L M f) := by
  -- `dim P + dim M_(n+2) = dim M_n`, as `e` maps `M_n` onto `M_(n+2)`.
  have hPdim := t.finrank_ker_toEnd_e_inf_eigenspace_add_finrank_eigenspace_add_two_natCast
    (K := K) (M := M) n
  set P := LinearMap.ker (toEnd K L M e) ⊓ (toEnd K L M h).eigenspace (n : K)
  set Q := ((toEnd K L M h).eigenspace ((n : K) + 2)).map (toEnd K L M f)
  have hQ : Q ≤ (toEnd K L M h).eigenspace (n : K) := by
    rintro - ⟨y, hy, rfl⟩
    simpa using t.lie_mem_eigenspace_sub_two hy
  -- `P ≤ ker e` and `Q ≤ range f` meet trivially.
  have hdisj : Disjoint P Q :=
    (t.symm.isCompl_range_toEnd_e_ker_toEnd_f.disjoint.mono_left LinearMap.map_le_range).symm
      |>.mono_left inf_le_left
  -- `f` is injective on `M_(n+2)`, so `dim Q = dim M_(n+2)`.
  have hfinj : Function.Injective
      ((toEnd K L M f).domRestrict ((toEnd K L M h).eigenspace ((n : K) + 2))) := by
    rw [LinearMap.injective_domRestrict_iff]
    have := t.disjoint_ker_toEnd_f_eigenspace_intCast (K := K) (M := M) (j := n + 2) (by omega)
    push_cast at this
    exact this.symm
  have hQdim : finrank K Q = finrank K ((toEnd K L M h).eigenspace ((n : K) + 2)) := by
    rw [show Q = _ from (LinearMap.range_domRestrict _ _).symm,
      LinearMap.finrank_range_of_inj hfinj]
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq P Q
  rw [hdisj.eq_bot, finrank_bot] at hsum
  exact (Submodule.eq_of_le_of_finrank_eq (sup_le inf_le_right hQ) (by omega)).symm

variable [FiniteDimensional K L]

/-- *$`[e, L(0)] = L(2)`.* For a zero-inclusive triple $`(h, e, f)` in a finite-dimensional Lie
algebra over a field of characteristic zero, {forward_lean}`ad e` maps the $`0`-eigenspace of
{forward_lean}`ad h` onto its $`2`-eigenspace. For the zero triple both sides vanish. -/
theorem map_ad_e_eigenspace_zero (t : IsSl2TripleOrZero h e f) :
    ((ad K L h).eigenspace 0).map (ad K L e) = (ad K L h).eigenspace 2 := by
  rw [ad_eq_toEnd]
  simpa using t.map_toEnd_e_eigenspace_intCast (K := K) (M := L) (j := 0) (by norm_num)

end Field

end IsSl2TripleOrZero

end TauCeti
