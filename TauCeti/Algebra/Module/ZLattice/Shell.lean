/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import TauCeti.Algebra.Module.ZLattice.Determinant
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Topology.MetricSpace.DiscreteAddSubgroup
import scripts.DocRoles

set_option doc.verso true

/-!
# Shells and representation numbers of a lattice

For a $`\mathbb{Z}`-submodule $`L` of a real normed space $`E` and a real number $`t`, the _shell_
of squared norm $`t` is the set of lattice vectors

$`\operatorname{shell}(L, t) = \{v \in L \mid \|v\|^2 = t\}`,

and the _representation number_ $`r_L(t)` is its cardinality. More generally, for $`\gamma : E` the
shell of the translate $`\gamma + L` is
$`\operatorname{cosetShell}(L, \gamma, t) = \{v \in L \mid \|\gamma + v\|^2 = t\}`, with cardinality
$`r_{\gamma+L}(t)`. In a real inner product space these are the counts that the theta series
$`\Theta_L(\tau) = \sum_{v \in L} e^{\pi i \|v\|^2 \tau}` and the coset theta series
$`\theta_{\gamma+L}` expand: grouping the terms by squared norm, $`r_L(t)` is the coefficient of
$`e^{\pi i t \tau}`. That identification is made in
{module -checked}`TauCeti.NumberTheory.ModularForms.ThetaSeries.QExpansion`.

The shells are sets with a finiteness theorem rather than {name}`Finset`s, since membership is not
decidable and the finiteness is the content: for a discrete $`L` in a proper space, such as a
finite-dimensional real normed space, every shell lies in a closed ball, which meets $`L` in
finitely many points.

This file proves that every shell is finite and that only finitely many squared norms up to any
bound are represented, that $`r_L(0) = 1` and that negative numbers are not represented; that the
representation numbers of a translate depend only on its coset (and so descend to
{name}`ZLattice.DiscriminantGroup` of $`L`), are unchanged by $`\gamma \mapsto -\gamma`, and are
invariant under linear isometries; that an even lattice represents only even natural numbers and an
integral lattice only natural numbers, and that for an even lattice $`L` and $`\gamma \in L^\vee`
the translate $`\gamma + L` represents only numbers congruent to $`\|\gamma\|^2` modulo $`2`; and
that for a full lattice $`L` in a real normed space of dimension $`n` the representation numbers
grow at most like $`t^{n/2}`, from the count of lattice points in a ball, which is $`O(R^n)`
({name}`ZLattice.ncard_closedBall_inter_isBigO`).

## Main definitions

* {forward}`ZLattice.shell` applied to $`L` and $`t`: the lattice vectors of squared norm $`t`.
* {forward}`ZLattice.representationNumber` applied to $`L` and $`t`: the number $`r_L(t)` of lattice
  vectors of squared norm $`t`.
* {forward}`ZLattice.cosetShell` applied to $`L`, $`\gamma` and $`t`: the lattice
  vectors $`v` with $`\|\gamma + v\|^2 = t`.
* {forward}`ZLattice.cosetRepresentationNumber` applied to $`L`, $`\gamma` and $`t`:
  their number $`r_{\gamma+L}(t)`.
* {forward}`ZLattice.cosetRepresentationNumberClass` applied to $`L`: the coset representation
  number $`r_{\gamma}(t)` descended to classes $`\gamma` in
  {name}`ZLattice.DiscriminantGroup` of $`L`.
* {forward}`ZLattice.representedNormsLE` applied to $`L` and $`t`: the squared
  norms $`s \le t` represented by $`L`.

## Main statements

* {forward}`ZLattice.finite_shell`, {forward}`ZLattice.finite_cosetShell`: shells of a discrete
  subgroup of a proper space are finite.
* {forward}`ZLattice.finite_representedNormsLE`: such a subgroup represents only finitely many
  squared norms up to any bound.
* {forward}`ZLattice.representationNumber_zero`: $`r_L(0) = 1`.
* {forward}`ZLattice.representationNumber_span_one`: the integer lattice represents each positive
  square twice and no nonsquare natural number.
* {forward}`ZLattice.cosetRepresentationNumber_add_mem`,
  {forward}`ZLattice.cosetRepresentationNumberClass_mk`,
  {forward}`ZLattice.cosetRepresentationNumber_neg`: $`r_{\gamma+L}` depends only on the coset
  $`\gamma + L`, descends to {name}`ZLattice.DiscriminantGroup` of $`L` (vanishing at $`0` on
  nonzero classes), and $`r_{-\gamma+L} = r_{\gamma+L}`.
* {forward}`ZLattice.representationNumber_comap`,
  {forward}`ZLattice.cosetRepresentationNumber_comap`: invariance under linear isometry
  equivalences.
* {forward}`ZLattice.IsEven.shell_eq_empty`, {forward}`ZLattice.IsIntegral.shell_eq_empty`: an even
  lattice has no vector of squared norm outside $`2\mathbb{N}`, an integral lattice none outside
  $`\mathbb{N}`.
* {forward}`ZLattice.IsEven.cosetShell_eq_empty`: for even $`L` and $`\gamma \in L^\vee`, the
  translate $`\gamma + L` has no vector of squared norm outside $`\|\gamma\|^2 + 2\mathbb{Z}`;
  {forward}`ZLattice.IsEven.cosetRepresentationNumber_div_eq_zero_of_not_modEq`: if moreover
  $`N \|\gamma\|^2 = 2 n`, then $`r_{\gamma+L}(2m / N) = 0` unless
  $`m \equiv n(\operatorname{mod}(N))`.
* {forward}`ZLattice.representationNumber_isBigO`: $`r_L(t) = O(t^{n/2})` as $`t \to \infty`.

## References

* J.-P. Serre, _A Course in Arithmetic_, Ch. VII §6.
* J. H. Conway and N. J. A. Sloane, _Sphere Packings, Lattices and Groups_, Chapter 2, §2.3.
-/

public section

open Filter Asymptotics Metric Module MeasureTheory
open scoped RealInnerProductSpace
open scoped Pointwise

namespace ZLattice

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-! ### Shells and representation numbers -/

/-- The shell of squared norm {lean}`t` of {lean}`L`: the vectors $`v \in L` with $`\|v\|^2 = t`. It
is finite when {lean}`L` is discrete in a proper space ({forward}`ZLattice.finite_shell`). -/
def shell (L : Submodule ℤ E) (t : ℝ) : Set E :=
  {v | v ∈ L ∧ ‖v‖ ^ 2 = t}

/-- The representation number $`r_L(t)`: the number of vectors of {lean}`L` of squared norm
{lean}`t`. For a discrete {lean}`L` in a proper space every shell is finite, so this is a genuine
count. -/
noncomputable def representationNumber (L : Submodule ℤ E) (t : ℝ) : ℕ :=
  (shell L t).ncard

/-- The shell of squared norm {lean}`t` of the translate $`\gamma + L`: the vectors $`v \in L` with
$`\|\gamma + v\|^2 = t`. For {lean}`γ` in the dual lattice these are the vectors of the coset
$`\gamma + L` of squared norm {lean}`t`, translated back into {lean}`L`. -/
def cosetShell (L : Submodule ℤ E) (γ : E) (t : ℝ) : Set E :=
  {v | v ∈ L ∧ ‖γ + v‖ ^ 2 = t}

/-- The representation number $`r_{\gamma+L}(t)` of the translate $`\gamma + L`: the number of
vectors $`v \in L` with $`\|\gamma + v\|^2 = t`. -/
noncomputable def cosetRepresentationNumber (L : Submodule ℤ E) (γ : E) (t : ℝ) : ℕ :=
  (cosetShell L γ t).ncard

variable {L : Submodule ℤ E} {t : ℝ}

@[simp]
theorem mem_shell {v : E} : v ∈ shell L t ↔ v ∈ L ∧ ‖v‖ ^ 2 = t :=
  Iff.rfl

@[simp]
theorem mem_cosetShell {γ v : E} : v ∈ cosetShell L γ t ↔ v ∈ L ∧ ‖γ + v‖ ^ 2 = t :=
  Iff.rfl

variable (L)

theorem representationNumber_def (t : ℝ) : representationNumber L t = (shell L t).ncard :=
  (rfl)

theorem cosetRepresentationNumber_def (γ : E) (t : ℝ) :
    cosetRepresentationNumber L γ t = (cosetShell L γ t).ncard :=
  (rfl)

theorem shell_subset (t : ℝ) : shell L t ⊆ L :=
  fun _ hv ↦ hv.1

theorem cosetShell_subset (γ : E) (t : ℝ) : cosetShell L γ t ⊆ L :=
  fun _ hv ↦ hv.1

/-- The shells of the translate $`0 + L` are the shells of {lean}`L`. -/
@[simp]
theorem cosetShell_zero_left (t : ℝ) : cosetShell L 0 t = shell L t := by
  ext v
  simp

@[simp]
theorem cosetRepresentationNumber_zero_left (t : ℝ) :
    cosetRepresentationNumber L 0 t = representationNumber L t := by
  rw [cosetRepresentationNumber_def, cosetShell_zero_left, representationNumber_def]

/-- The only lattice vector of squared norm $`0` is $`0`. -/
@[simp]
theorem shell_zero : shell L 0 = {0} := by
  ext v
  simp only [mem_shell, Set.mem_singleton_iff, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    pow_eq_zero_iff, norm_eq_zero]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ L.zero_mem, h⟩⟩

/-- A lattice represents $`0` exactly once: $`r_L(0) = 1`. -/
@[simp]
theorem representationNumber_zero : representationNumber L 0 = 1 := by
  rw [representationNumber_def, shell_zero, Set.ncard_singleton]

/-- No translate of a lattice has a vector of negative squared norm. -/
theorem cosetShell_eq_empty_of_neg (γ : E) (ht : t < 0) : cosetShell L γ t = ∅ :=
  Set.eq_empty_of_forall_notMem fun v hv ↦ (hv.2 ▸ ht).not_ge (by positivity)

theorem cosetRepresentationNumber_eq_zero_of_neg (γ : E) (ht : t < 0) :
    cosetRepresentationNumber L γ t = 0 := by
  rw [cosetRepresentationNumber_def, cosetShell_eq_empty_of_neg L γ ht, Set.ncard_empty]

/-- A lattice has no vector of negative squared norm. -/
theorem shell_eq_empty_of_neg (ht : t < 0) : shell L t = ∅ := by
  simpa using cosetShell_eq_empty_of_neg L 0 ht

theorem representationNumber_eq_zero_of_neg (ht : t < 0) : representationNumber L t = 0 := by
  simpa using cosetRepresentationNumber_eq_zero_of_neg L 0 ht

/-- The shell of squared norm {lean}`t` of $`\gamma + L` lies in the closed ball of radius
$`\sqrt{t}` about $`-\gamma`. -/
theorem cosetShell_subset_closedBall (γ : E) (t : ℝ) :
    cosetShell L γ t ⊆ closedBall (-γ) √t ∩ L := fun v ⟨hv, h⟩ ↦ by
  rw [Set.mem_inter_iff, mem_closedBall, dist_eq_norm, sub_neg_eq_add, add_comm, ← h,
    Real.sqrt_sq (norm_nonneg _)]
  exact ⟨le_rfl, hv⟩

/-- The shell of squared norm {lean}`t` of {lean}`L` lies in the closed ball of radius $`\sqrt{t}`
about $`0`. -/
theorem shell_subset_closedBall (t : ℝ) : shell L t ⊆ closedBall 0 √t ∩ L := by
  simpa using cosetShell_subset_closedBall L 0 t

/-! ### Dependence on the coset -/

/-- Translating {lean}`γ` by a lattice vector {lean}`w` translates the shells of $`\gamma + L` by
$`-w`. -/
theorem cosetShell_add_mem (γ : E) {w : E} (hw : w ∈ L) (t : ℝ) :
    cosetShell L (γ + w) t = (· - w) '' cosetShell L γ t := by
  ext v
  simp only [mem_cosetShell, Set.mem_image]
  refine ⟨fun ⟨hv, h⟩ ↦ ⟨w + v, ⟨add_mem hw hv, by rwa [← add_assoc]⟩, by abel⟩, ?_⟩
  rintro ⟨u, ⟨hu, h⟩, rfl⟩
  exact ⟨sub_mem hu hw, by rwa [add_add_sub_cancel]⟩

/-- The representation numbers of $`\gamma + L` depend only on the coset of {lean}`γ` modulo
{lean}`L`. -/
theorem cosetRepresentationNumber_add_mem (γ : E) {w : E} (hw : w ∈ L) (t : ℝ) :
    cosetRepresentationNumber L (γ + w) t = cosetRepresentationNumber L γ t := by
  rw [cosetRepresentationNumber_def, cosetShell_add_mem L γ hw,
    Set.ncard_image_of_injective _ (sub_left_injective (b := w)), cosetRepresentationNumber_def]

/-- Translates by vectors congruent modulo {lean}`L` have the same representation numbers. -/
theorem cosetRepresentationNumber_eq_of_sub_mem {γ δ : E} (h : γ - δ ∈ L) (t : ℝ) :
    cosetRepresentationNumber L γ t = cosetRepresentationNumber L δ t := by
  simpa using cosetRepresentationNumber_add_mem L δ h t

/-- Negating {lean}`γ` negates the shells of $`\gamma + L`. -/
theorem cosetShell_neg (γ : E) (t : ℝ) : cosetShell L (-γ) t = -cosetShell L γ t := by
  ext v
  simp only [mem_cosetShell, Set.mem_neg, neg_mem_iff]
  rw [← norm_neg (-γ + v), neg_add, neg_neg]

/-- The translates $`\gamma + L` and $`-\gamma + L` have the same representation numbers. -/
@[simp]
theorem cosetRepresentationNumber_neg (γ : E) (t : ℝ) :
    cosetRepresentationNumber L (-γ) t = cosetRepresentationNumber L γ t := by
  rw [cosetRepresentationNumber_def, cosetShell_neg, ← Set.image_neg_eq_neg,
    Set.ncard_image_of_injective _ neg_injective, cosetRepresentationNumber_def]

/-- The integer lattice represents zero once, each positive square twice, and no other natural
number. These are the coefficients for the period-two expansion. -/
theorem representationNumber_span_one (m : ℕ) :
    representationNumber (Submodule.span ℤ {1} : Submodule ℤ ℝ) m =
      if m = 0 then 1 else if IsSquare m then 2 else 0 := by
  classical
  by_cases hm : m = 0
  · simp [hm]
  simp only [ite_eq_right hm]
  have hmem (z : ℤ) : (z : ℝ) ∈ (Submodule.span ℤ {1} : Submodule ℤ ℝ) :=
    Submodule.mem_span_singleton.mpr ⟨z, by simp⟩
  by_cases hs : IsSquare m
  · obtain ⟨n, rfl⟩ := hs
    have hn : n ≠ 0 := by aesop
    have hpair : shell (Submodule.span ℤ {1} : Submodule ℤ ℝ) (n * n) = {(n : ℝ), -(n : ℝ)} := by
      ext x
      simp only [mem_shell, Real.norm_eq_abs, sq_abs, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      constructor
      · intro hx
        exact sq_eq_sq_iff_eq_or_eq_neg.mp (by nlinarith [hx.2])
      · rintro (rfl | rfl)
        · exact ⟨hmem n, by ring⟩
        · exact ⟨by simpa using hmem (-(n : ℤ)), by ring⟩
    rw [representationNumber_def, Nat.cast_mul, hpair,
      Set.ncard_pair (by exact_mod_cast (by omega : (n : ℤ) ≠ -n))]
    simp [show IsSquare (n * n) from ⟨n, rfl⟩]
  · have hempty : shell (Submodule.span ℤ {1} : Submodule ℤ ℝ) m = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      rw [mem_shell] at hx
      obtain ⟨z, rfl⟩ := Submodule.mem_span_singleton.mp hx.1
      have hsq : (z.natAbs : ℝ) ^ 2 = m := by
        have hz : ((z.natAbs : ℤ) : ℝ) ^ 2 = (z : ℝ) ^ 2 := by
          exact_mod_cast Int.natAbs_sq z
        have hx' : (z : ℝ) ^ 2 = m := by
          simpa only [zsmul_eq_mul, mul_one, Real.norm_eq_abs, sq_abs] using hx.2
        exact hz.trans hx'
      exact hs ⟨z.natAbs, by exact_mod_cast (by nlinarith [hsq] : (m : ℝ) = z.natAbs * z.natAbs)⟩
    simp [representationNumber_def, hempty, hs]

/-! ### Invariance under isometries -/

section Isometry

variable [NormedSpace ℝ E] [NormedSpace ℝ F] (e : F ≃ₗᵢ[ℝ] E)

/-- A linear isometry equivalence {lean}`e` carries the shells of the pull-back of {lean}`L` along
{lean}`e` to the shells of {lean}`L`. -/
theorem cosetShell_comap (γ : F) (t : ℝ) :
    cosetShell (ZLattice.comap ℝ L e.toLinearEquiv.toLinearMap) γ t =
      e ⁻¹' cosetShell L (e γ) t := by
  ext v
  simp [← map_add, e.norm_map]

/-- Representation numbers of translates are invariant under linear isometry equivalences. -/
@[simp]
theorem cosetRepresentationNumber_comap (γ : F) (t : ℝ) :
    cosetRepresentationNumber (ZLattice.comap ℝ L e.toLinearEquiv.toLinearMap) γ t =
      cosetRepresentationNumber L (e γ) t := by
  rw [cosetRepresentationNumber_def, cosetShell_comap,
    Set.ncard_preimage_of_injective_subset_range e.injective (by simp [e.surjective.range_eq]),
    cosetRepresentationNumber_def]

/-- A linear isometry equivalence {lean}`e` carries the shells of the pull-back of {lean}`L` along
{lean}`e` to the shells of {lean}`L`. -/
theorem shell_comap (t : ℝ) :
    shell (ZLattice.comap ℝ L e.toLinearEquiv.toLinearMap) t = e ⁻¹' shell L t := by
  simpa using cosetShell_comap L e 0 t

/-- Representation numbers are invariant under linear isometry equivalences. -/
@[simp]
theorem representationNumber_comap (t : ℝ) :
    representationNumber (ZLattice.comap ℝ L e.toLinearEquiv.toLinearMap) t =
      representationNumber L t := by
  simpa using cosetRepresentationNumber_comap L e 0 t

end Isometry

/-! ### Finiteness -/

section Finite

variable [ProperSpace E] [DiscreteTopology L]

/-- The shells of a translate of a discrete subgroup of a proper space are finite. -/
theorem finite_cosetShell (γ : E) (t : ℝ) : (cosetShell L γ t).Finite :=
  (L.toAddSubgroup.finite_inter isBounded_closedBall).subset (cosetShell_subset_closedBall L γ t)

/-- The shells of a discrete subgroup of a proper space are finite. -/
theorem finite_shell (t : ℝ) : (shell L t).Finite := by
  simpa using finite_cosetShell L 0 t

variable {L}

/-- $`r_{\gamma+L}(t)` vanishes exactly when the shell is empty. -/
theorem cosetRepresentationNumber_eq_zero_iff {γ : E} :
    cosetRepresentationNumber L γ t = 0 ↔ cosetShell L γ t = ∅ :=
  Set.ncard_eq_zero (finite_cosetShell L γ t)

/-- $`r_L(t)` vanishes exactly when no lattice vector has squared norm {lean}`t`. -/
theorem representationNumber_eq_zero_iff :
    representationNumber L t = 0 ↔ shell L t = ∅ :=
  Set.ncard_eq_zero (finite_shell L t)

end Finite

/-! ### The represented squared norms up to a bound -/

section RepresentedNorms

/-- The squared norms $`s \le t` represented by {lean}`L`: the real numbers $`s \le t` whose shell
in {lean}`L` is nonempty. It is finite when {lean}`L` is discrete in a proper space
({forward}`ZLattice.finite_representedNormsLE`). -/
def representedNormsLE (L : Submodule ℤ E) (t : ℝ) : Set ℝ :=
  {s | s ≤ t ∧ (shell L s).Nonempty}

variable {L}

/-- {lean}`L` represents $`s \le t` exactly when some vector of {lean}`L` has squared norm
{lean}`s`. -/
@[simp]
theorem mem_representedNormsLE {s : ℝ} :
    s ∈ representedNormsLE L t ↔ s ≤ t ∧ (shell L s).Nonempty :=
  Iff.rfl

/-- The squared norm of a lattice vector of squared norm at most {lean}`t` is represented. -/
theorem norm_sq_mem_representedNormsLE {v : E} (hv : v ∈ L) (ht : ‖v‖ ^ 2 ≤ t) :
    ‖v‖ ^ 2 ∈ representedNormsLE L t :=
  ⟨ht, v, hv, rfl⟩

variable (L) [ProperSpace E] [DiscreteTopology L]

/-- A discrete subgroup of a proper space represents only finitely many squared norms up to any
bound. -/
theorem finite_representedNormsLE (t : ℝ) : (representedNormsLE L t).Finite :=
  ((L.toAddSubgroup.finite_inter (isBounded_closedBall (x := 0) (r := √t))).image
    fun v ↦ ‖v‖ ^ 2).subset
    fun _ ⟨hst, v, hv, hvs⟩ ↦
      ⟨v, ⟨by simpa using Real.abs_le_sqrt (hvs.trans_le hst), hv⟩, hvs⟩

end RepresentedNorms

/-! ### The represented numbers of even and integral lattices -/

variable {L}

/-- An even lattice only represents even natural numbers. -/
theorem IsEven.shell_eq_empty (h : IsEven L) (ht : ¬ ∃ m : ℕ, t = 2 * m) : shell L t = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun v ⟨hv, hvt⟩ ↦ ht ?_
  obtain ⟨m, hm⟩ := isEven_iff.mp h v hv
  have hm0 : 0 ≤ m := by
    have : (0 : ℝ) ≤ 2 * m := hm ▸ by positivity
    exact_mod_cast (by linarith : (0 : ℝ) ≤ m)
  lift m to ℕ using hm0
  exact ⟨m, by rw [← hvt, hm]; norm_cast⟩

theorem IsEven.representationNumber_eq_zero (h : IsEven L) (ht : ¬ ∃ m : ℕ, t = 2 * m) :
    representationNumber L t = 0 := by
  rw [representationNumber_def, h.shell_eq_empty ht, Set.ncard_empty]

section Inner

variable [InnerProductSpace ℝ E]

/-- An integral lattice only represents natural numbers. -/
theorem IsIntegral.shell_eq_empty (h : IsIntegral L) (ht : ¬ ∃ m : ℕ, t = m) : shell L t = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun v ⟨hv, hvt⟩ ↦ ht ?_
  obtain ⟨m, hm⟩ := isIntegral_iff.mp h v hv v hv
  rw [real_inner_self_eq_norm_sq, hvt] at hm
  have hm0 : 0 ≤ m := by
    have : (0 : ℝ) ≤ m := hm ▸ hvt ▸ by positivity
    exact_mod_cast this
  lift m to ℕ using hm0
  exact ⟨m, by rw [hm]; norm_cast⟩

theorem IsIntegral.representationNumber_eq_zero (h : IsIntegral L) (ht : ¬ ∃ m : ℕ, t = m) :
    representationNumber L t = 0 := by
  rw [representationNumber_def, h.shell_eq_empty ht, Set.ncard_empty]

/-- For an even lattice {lean}`L` and {lean}`γ ∈ L^∨`, the translate $`\gamma + L` only represents
numbers congruent to $`\|\gamma\|^2` modulo $`2`: the half-norm $`\|\gamma\|^2 / 2` is well defined
modulo $`\mathbb{Z}` on the coset. -/
theorem IsEven.cosetShell_eq_empty (h : IsEven L) {γ : E} (hγ : γ ∈ dual L)
    (ht : ¬ ∃ j : ℤ, t = ‖γ‖ ^ 2 + 2 * j) : cosetShell L γ t = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun v ⟨hv, hvt⟩ ↦ ht ?_
  obtain ⟨j, hj⟩ := h.exists_norm_add_sq_sub_norm_sq_eq hγ hv
  exact ⟨j, by rw [← hvt, ← hj]; ring⟩

/-- For an even lattice {lean}`L` and {lean}`γ ∈ L^∨`, the representation number $`r_{\gamma+L}(t)`
vanishes unless $`t \in \|\gamma\|^2 + 2\mathbb{Z}`. -/
theorem IsEven.cosetRepresentationNumber_eq_zero (h : IsEven L) {γ : E} (hγ : γ ∈ dual L)
    (ht : ¬ ∃ j : ℤ, t = ‖γ‖ ^ 2 + 2 * j) : cosetRepresentationNumber L γ t = 0 := by
  rw [cosetRepresentationNumber_def, h.cosetShell_eq_empty hγ ht, Set.ncard_empty]

/-- For an even lattice {lean}`L`, {lean}`γ ∈ L^∨` and a positive integer {lean}`N` with
$`N \|\gamma\|^2 = 2 n`, the representation number $`r_{\gamma+L}(2m / N)` vanishes unless
$`m \equiv n(\operatorname{mod}(N))`. -/
theorem IsEven.cosetRepresentationNumber_div_eq_zero_of_not_modEq (h : IsEven L) {γ : E}
    (hγ : γ ∈ dual L) {N : ℕ} (hN : 0 < N) {n : ℤ} (hn : N * ‖γ‖ ^ 2 = 2 * n) {m : ℤ}
    (hm : ¬ m ≡ n [ZMOD N]) : cosetRepresentationNumber L γ (2 * m / N) = 0 := by
  refine h.cosetRepresentationNumber_eq_zero hγ ?_
  rintro ⟨j, hj⟩
  -- `2m / N = ‖γ‖² + 2j` gives `m = n + N j`.
  rw [div_eq_iff (Nat.cast_ne_zero.mpr hN.ne')] at hj
  have h2 : (m : ℝ) = ((n + N * j : ℤ) : ℝ) := by
    push_cast
    linear_combination hj / 2 + hn / 2
  exact hm (Int.modEq_iff_dvd.mpr ⟨j, by linarith [Int.cast_injective h2]⟩).symm

end Inner

/-! ### Coset representation numbers on the discriminant group -/

section DiscriminantGroup

variable [InnerProductSpace ℝ E]

/-- The representation number $`r_{\gamma}(t) = r_{x+L}(t)` of a class {lean}`γ` of the discriminant
group $`L^\vee / (L \cap L^\vee)`: the number of vectors $`v \in L` with $`\|x + v\|^2 = t`, for any
representative $`x \in L^\vee` of {lean}`γ` ({forward}`cosetRepresentationNumberClass_mk`). -/
noncomputable def cosetRepresentationNumberClass (L : Submodule ℤ E)
    (γ : DiscriminantGroup L) (t : ℝ) : ℕ :=
  Quotient.liftOn' γ (fun x : dual L ↦ cosetRepresentationNumber L (x : E) t) fun x y h ↦
    cosetRepresentationNumber_eq_of_sub_mem L
      ((discriminantGroup_mk_eq_mk_iff x y).mp (Quotient.sound' h)) t

/-- On the class of $`x \in L^\vee`, {name}`cosetRepresentationNumberClass` is
{name}`cosetRepresentationNumber`. -/
@[simp]
theorem cosetRepresentationNumberClass_mk (L : Submodule ℤ E) (x : dual L) (t : ℝ) :
    cosetRepresentationNumberClass L (Submodule.Quotient.mk x) t =
      cosetRepresentationNumber L (x : E) t :=
  (rfl)

/-- At the zero class of {lean}`DiscriminantGroup L`, the coset representation number is $`r_L(t)`.
-/
@[simp]
theorem cosetRepresentationNumberClass_zero_left (L : Submodule ℤ E) (t : ℝ) :
    cosetRepresentationNumberClass L 0 t = representationNumber L t := by
  rw [← Submodule.Quotient.mk_zero, cosetRepresentationNumberClass_mk, ZeroMemClass.coe_zero,
    cosetRepresentationNumber_zero_left]

/-- A nonzero class in {lean}`DiscriminantGroup L` does not represent squared norm $`0`. -/
theorem cosetRepresentationNumberClass_zero_right_of_ne_zero (L : Submodule ℤ E)
    {γ : DiscriminantGroup L} (hγ : γ ≠ 0) :
    cosetRepresentationNumberClass L γ 0 = 0 := by
  induction γ using Submodule.Quotient.induction_on with
  | H x =>
    have hempty : cosetShell L (x : E) 0 = ∅ :=
      Set.eq_empty_of_forall_notMem fun v hv ↦ by
        obtain ⟨hv, hvt⟩ := mem_cosetShell.mp hv
        have hx0 : (x : E) + v = 0 := by simpa using hvt
        exact hγ ((discriminantGroup_mk_eq_zero_iff x).mpr
          (eq_neg_of_add_eq_zero_left hx0 ▸ neg_mem hv))
    rw [cosetRepresentationNumberClass_mk, cosetRepresentationNumber_def, hempty, Set.ncard_empty]

/-- Opposite classes in {lean}`DiscriminantGroup L` have the same representation numbers. -/
@[simp]
theorem cosetRepresentationNumberClass_neg (L : Submodule ℤ E) (γ : DiscriminantGroup L)
    (t : ℝ) :
    cosetRepresentationNumberClass L (-γ) t = cosetRepresentationNumberClass L γ t := by
  induction γ using Submodule.Quotient.induction_on with
  | H x => rw [← Submodule.Quotient.mk_neg, cosetRepresentationNumberClass_mk,
      cosetRepresentationNumberClass_mk, NegMemClass.coe_neg, cosetRepresentationNumber_neg]

/-- No class of {lean}`DiscriminantGroup L` represents a negative squared norm. -/
theorem cosetRepresentationNumberClass_eq_zero_of_neg (L : Submodule ℤ E)
    (γ : DiscriminantGroup L) {t : ℝ} (ht : t < 0) :
    cosetRepresentationNumberClass L γ t = 0 := by
  induction γ using Submodule.Quotient.induction_on with
  | H x => exact cosetRepresentationNumber_eq_zero_of_neg L (x : E) ht

end DiscriminantGroup

/-! ### Growth of the representation numbers -/

section Growth

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E] (L) [DiscreteTopology L] [IsZLattice ℝ L]

/-- The representation numbers of a full lattice in a real normed space of dimension $`n` grow at
most like $`t^{n/2}`: $`r_L(t) = O(t^{n/2})` as $`t \to \infty`. -/
theorem representationNumber_isBigO :
    (fun t : ℝ ↦ (representationNumber L t : ℝ)) =O[atTop]
      fun t ↦ t ^ ((finrank ℝ E : ℝ) / 2) := by
  have hball := (ncard_closedBall_inter_isBigO L).comp_tendsto Real.tendsto_sqrt_atTop
  refine IsBigO.trans ?_ (hball.congr' (Eventually.of_forall fun _ ↦ rfl) ?_)
  · refine IsBigO.of_bound 1 (Eventually.of_forall fun t ↦ ?_)
    simp only [Real.norm_natCast, Function.comp_apply, one_mul]
    exact Nat.cast_le.mpr (Set.ncard_le_ncard (shell_subset_closedBall L t)
      (L.toAddSubgroup.finite_inter isBounded_closedBall))
  · filter_upwards [eventually_ge_atTop 0] with t ht
    rw [Function.comp_apply, Real.pow_sqrt_eq_rpow ht]

end Growth

end ZLattice
