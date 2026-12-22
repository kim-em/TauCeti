/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Weights.RootSystem
public import TauCeti.Algebra.Lie.Sl2.Spectrum
import TauCeti.Algebra.Lie.Weights.Diagonalizable
import scripts.DocRoles

set_option doc.verso true

/-!
# Integrality of the weights of a module over a semisimple Lie algebra

Let $`L` be a finite-dimensional Lie algebra with non-degenerate Killing form over a field of
characteristic zero, let $`H` be a splitting Cartan subalgebra, and let $`M` be a finite-dimensional
$`L`-module. This file defines when a linear form is an *integral weight* and proves that module
weights are integral: for every weight $`\chi` of $`M` and every root $`\alpha`, the scalar
$`\chi(\alpha^\vee)` is an integer.

The proof here is the standard reduction to rank one that organises the whole highest-weight theory.
A nonzero root $`\alpha` carries an $`sl_2` triple $`\langle e_a, h_a, f_a\rangle` with
$`e_a \in L_\alpha`, $`f_a \in L_{(-}\alpha_)` and, by Mathlib's {name}`IsSl2Triple.h_eq_coroot`,
$`h_a = \alpha^\vee`. Restricting $`M` along that triple turns $`\chi(\alpha^\vee)` into an
eigenvalue of the Cartan element of an $`sl_2` triple on a finite-dimensional module, and those are
integers by {name}`TauCeti.exists_int_of_hasEigenvalue`.

The integrality results do *not* assume that the base field is algebraically closed: only the
existence of the root system and of the triple attached to $`\alpha` is needed, and both are
available as soon as $`H` is splitting ({name}`LieModule.IsTriangularizable` for $`K`, $`H` and
$`L`). And the weight spaces are Mathlib's *generalized* weight spaces, which is all that is
available before the diagonalizability theorem for the Cartan action; a weight $`\chi` enters the
argument only through {name}`LieModule.Weight.hasEigenvalueAt`, which extracts an honest
eigenvector of a single $`x : H` from a nonzero generalized weight space.

The refinements {forward}`TauCeti.exists_nat_of_lie_coroot_eq_smul_of_forall_rootSpace_lie_eq_zero`
and {forward}`TauCeti.exists_nat_neg_of_lie_coroot_eq_smul_of_forall_rootSpace_neg_lie_eq_zero`
replace $`\mathbb{Z}` by $`\mathbb{N}` and by $`-\mathbb{N}` for a vector on which $`\alpha^\vee`
acts by a scalar and which is killed by the root space $`L_\alpha`, respectively by
$`L_{(-}\alpha_)`: that is, for a highest, respectively lowest, weight vector in the $`\alpha`
direction. The first is the form in which the classification of the finite-dimensional irreducibles
consumes integrality: restricting a highest weight vector to the $`sl_2` of each simple root is what
forces its weight to be dominant integral.

## Main results

* {forward}`TauCeti.IsIntegralWeight`: a linear form takes integer values on every coroot. The
  integral weights contain $`0` and are closed under addition, negation, subtraction and
  $`\mathbb{Z}`-scaling ({forward}`TauCeti.isIntegralWeight_zero`,
  {forward}`TauCeti.IsIntegralWeight.add`, {forward}`TauCeti.IsIntegralWeight.neg`,
  {forward}`TauCeti.IsIntegralWeight.sub`, {forward}`TauCeti.IsIntegralWeight.zsmul`).
* {forward}`TauCeti.exists_int_of_hasEigenvalue_coroot`: every eigenvalue of a coroot $`\alpha^\vee`
  acting on a finite-dimensional module is an integer.
* {forward}`TauCeti.exists_int_apply_coroot`: *integrality of weights.* For a weight $`\chi` of a
  finite-dimensional module and a root $`\alpha`, the value $`\chi(\alpha^\vee)` is an integer.
* {forward}`TauCeti.isIntegralWeight_of_weight`: a weight of a finite-dimensional module is an
  integral weight.
* {forward}`TauCeti.exists_int_apply_of_mem_span_coroot`: a weight of a finite-dimensional module is
  $`\mathbb{Z}`-valued on the whole coroot lattice, the $`\mathbb{Z}`-span of the coroots.
* {forward}`TauCeti.exists_nat_of_lie_coroot_eq_smul_of_forall_rootSpace_lie_eq_zero` and
  {forward}`TauCeti.exists_nat_neg_of_lie_coroot_eq_smul_of_forall_rootSpace_neg_lie_eq_zero`: a
  nonzero vector on which $`\alpha^\vee` acts by the scalar $`\mu` and which is killed by the root
  space $`L_\alpha`, respectively $`L_{(-}\alpha_)`, forces $`\mu` to be a natural number,
  respectively minus a natural number.
* {forward}`TauCeti.exists_nat_of_lie_coroot_eq_smul_of_pow_toEnd_eq_zero`: the same conclusion
  $`\mu \in \mathbb{N}` in a module of any dimension, when a power of a nonzero vector of
  $`L_{(-}\alpha_)` annihilates the vector.
* {forward}`TauCeti.forall_rootSpace_neg_lie_eq_zero_of_lie_coroot_eq_zero_of_forall_rootSpace_lie_eq_zero`:
  a finite-dimensional $`sl_2` string starting at coroot weight zero stops immediately in the
  negative-root direction.
* {forward}`TauCeti.forall_rootSpace_lie_eq_zero_of_lie_coroot_eq_zero_of_forall_rootSpace_neg_lie_eq_zero`:
  the corresponding statement in the positive-root direction.
* {forward}`TauCeti.genWeightSpace_sub_root_ne_bot_of_one_le`: a weight with positive coroot pairing
  can be lowered by that root, assuming algebraic closure to identify generalized and honest
  weight spaces.
* {forward}`TauCeti.genWeightSpaceOf_coroot_eq_bot_of_forall_ne_intCast`: the generalized eigenspace
  of a coroot at a non-integer scalar vanishes.

## References

* J. E. Humphreys, _Introduction to Lie Algebras and Representation Theory_, GTM 9, Chapter VI, §20.

{forward}`TauCeti.genWeightSpaceOf_coroot_eq_bot_of_forall_ne_intCast` extracts an honest
eigenvector from a nonzero generalized weight space by the argument of Mathlib's
{name}`LieModule.Weight.hasEigenvalueAt`.
-/

public section

namespace TauCeti

open LieAlgebra LieModule Module

universe u v w

variable {K : Type u} {L : Type v} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra]
  {M : Type w} [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
  [FiniteDimensional K M]

section Split

variable [IsTriangularizable K H L]

/-! ### The spectrum of a coroot -/

/-- *The eigenvalues of a coroot are integers.* Every eigenvalue of the action of a coroot
$`\alpha^\vee` on a finite-dimensional module is an integer.

The weight {lean}`α` is arbitrary: the roots carry the content, while the coroot of a zero weight is
zero and has only the eigenvalue $`0`. -/
theorem exists_int_of_hasEigenvalue_coroot {α : Weight K H L} {μ : K}
    (hμ : (toEnd K H M (IsKilling.coroot α)).HasEigenvalue μ) :
    ∃ z : ℤ, μ = (z : K) := by
  by_cases hα : α.IsNonZero
  · obtain ⟨h, e, f, ht, he, hf⟩ := IsKilling.exists_isSl2Triple_of_weight_isNonZero hα
    refine exists_int_of_hasEigenvalue (M := M) ht ?_
    rw [ht.h_eq_coroot hα he hf]
    exact hμ
  · rw [IsKilling.coroot_eq_zero_iff.2 (not_not.1 hα)] at hμ
    obtain ⟨v, hv, hv0⟩ := hμ.exists_hasEigenvector
    have hsmul : μ • v = 0 := by simpa using (Module.End.mem_eigenspace_iff.1 hv).symm
    exact ⟨0, by simpa using (smul_eq_zero.1 hsmul).resolve_right hv0⟩

/-- *No generalized eigenvalues of a coroot off the integers.* The generalized eigenspace of the
coroot $`\alpha^\vee` on a finite-dimensional module vanishes at every scalar that is not an
integer.

This is deliberately not a {tactic}`simp` lemma: the hypothesis {lean}`hμ` cannot be discharged by
{tactic}`simp` from the left-hand side alone. -/
theorem genWeightSpaceOf_coroot_eq_bot_of_forall_ne_intCast {α : Weight K H L}
    {μ : K} (hμ : ∀ z : ℤ, μ ≠ (z : K)) :
    genWeightSpaceOf M μ (IsKilling.coroot α) = ⊥ := by
  by_contra hbot
  obtain ⟨k : ℕ, hk : (toEnd K H M (IsKilling.coroot α)).genEigenspace μ k ≠ ⊥⟩ := by
    simpa [genWeightSpaceOf, ← Module.End.iSup_genEigenspace_eq] using hbot
  obtain ⟨z, hz⟩ :=
    exists_int_of_hasEigenvalue_coroot (Module.End.hasEigenvalue_of_hasGenEigenvalue hk)
  exact hμ z hz

/-! ### Integrality of weights -/

/-- A weight is *integral* when it takes integer values on every coroot. -/
def IsIntegralWeight (lam : Module.Dual K H) : Prop :=
  ∀ α : Weight K H L, ∃ n : ℤ, lam (IsKilling.coroot α) = (n : K)

omit [CharZero K] [IsTriangularizable K H L] in
/-- A linear form is integral if it takes an integer value on every coroot. -/
theorem isIntegralWeight_of_forall_exists_int_apply_coroot {lam : Module.Dual K H}
    (h : ∀ α : Weight K H L, ∃ n : ℤ, lam (IsKilling.coroot α) = (n : K)) :
    IsIntegralWeight lam :=
  h

omit [CharZero K] [IsTriangularizable K H L] in
/-- An integral weight takes an integer value on each coroot. -/
theorem IsIntegralWeight.exists_int_apply_coroot {lam : Module.Dual K H}
    (hlam : IsIntegralWeight lam) (α : Weight K H L) :
    ∃ n : ℤ, lam (IsKilling.coroot α) = (n : K) :=
  hlam α

omit [CharZero K] [IsTriangularizable K H L] in
/-- *The zero weight is integral.* -/
@[simp]
theorem isIntegralWeight_zero : IsIntegralWeight (0 : Module.Dual K H) :=
  isIntegralWeight_of_forall_exists_int_apply_coroot fun _ ↦ ⟨0, by simp⟩

omit [CharZero K] [IsTriangularizable K H L] in
/-- *A sum of integral weights is integral.* -/
theorem IsIntegralWeight.add {lam mu : Module.Dual K H} (hlam : IsIntegralWeight lam)
    (hmu : IsIntegralWeight mu) : IsIntegralWeight (lam + mu) :=
  isIntegralWeight_of_forall_exists_int_apply_coroot fun α ↦ by
    obtain ⟨m, hm⟩ := hlam.exists_int_apply_coroot α
    obtain ⟨n, hn⟩ := hmu.exists_int_apply_coroot α
    exact ⟨m + n, by rw [LinearMap.add_apply, hm, hn, Int.cast_add]⟩

omit [CharZero K] [IsTriangularizable K H L] in
/-- *The negative of an integral weight is integral.* -/
theorem IsIntegralWeight.neg {lam : Module.Dual K H} (hlam : IsIntegralWeight lam) :
    IsIntegralWeight (-lam) :=
  isIntegralWeight_of_forall_exists_int_apply_coroot fun α ↦ by
    obtain ⟨n, hn⟩ := hlam.exists_int_apply_coroot α
    exact ⟨-n, by rw [LinearMap.neg_apply, hn, Int.cast_neg]⟩

omit [CharZero K] [IsTriangularizable K H L] in
/-- *A difference of integral weights is integral.* -/
theorem IsIntegralWeight.sub {lam mu : Module.Dual K H} (hlam : IsIntegralWeight lam)
    (hmu : IsIntegralWeight mu) : IsIntegralWeight (lam - mu) := by
  rw [sub_eq_add_neg]
  exact hlam.add hmu.neg

omit [CharZero K] [IsTriangularizable K H L] in
/-- *An integer multiple of an integral weight is integral.* -/
theorem IsIntegralWeight.zsmul {lam : Module.Dual K H} (hlam : IsIntegralWeight lam) (z : ℤ) :
    IsIntegralWeight (z • lam) :=
  isIntegralWeight_of_forall_exists_int_apply_coroot fun α ↦ by
    obtain ⟨n, hn⟩ := hlam.exists_int_apply_coroot α
    exact ⟨z * n, by rw [LinearMap.smul_apply, hn, zsmul_eq_mul, Int.cast_mul]⟩

/-- *Integrality of the weights of a finite-dimensional module.* For every weight {lean}`χ` of a
finite-dimensional module {lean}`M` over a Killing-semisimple Lie algebra and every root {lean}`α`,
the value $`\chi(\alpha^\vee)` is an integer.

The nonzero weights {lean}`α` of {lean}`L` are the roots and carry the content; a zero weight has
zero coroot, and is allowed here only so that no side condition is carried around.

By {name}`LieAlgebra.IsKilling.rootSystem_coroot_apply` the element $`\alpha^\vee` is the coroot of
the Mathlib root system {lean}`LieAlgebra.IsKilling.rootSystem H`, so this is integrality in the
sense that the dominance conditions of the highest-weight classification use. -/
theorem exists_int_apply_coroot (χ : Weight K H M) (α : Weight K H L) :
    ∃ z : ℤ, χ (IsKilling.coroot α) = (z : K) :=
  exists_int_of_hasEigenvalue_coroot (χ.hasEigenvalueAt _)

/-- *The weights of a finite-dimensional module are integral.* -/
theorem isIntegralWeight_of_weight (χ : Weight K H M) :
    IsIntegralWeight (χ : Module.Dual K H) :=
  isIntegralWeight_of_forall_exists_int_apply_coroot fun α ↦ exists_int_apply_coroot χ α

/-- *A weight is $`\mathbb{Z}`-valued on the coroot lattice.* The coroots of a Killing-semisimple
Lie algebra span a $`\mathbb{Z}`-lattice in the Cartan subalgebra, and every weight of a
finite-dimensional module takes integer values on it.

The span is over all weights of {lean}`L` rather than over the roots alone; the two agree, the
coroot of the zero weight being zero. -/
theorem exists_int_apply_of_mem_span_coroot (χ : Weight K H M) {x : H}
    (hx : x ∈ Submodule.span ℤ (Set.range (IsKilling.coroot (K := K) (L := L) (H := H)))) :
    ∃ z : ℤ, χ x = (z : K) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨α, rfl⟩ := hx
    exact exists_int_apply_coroot χ α
  | zero => exact ⟨0, by rw [← Weight.toLinear_apply, map_zero]; simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨z, hz⟩ := hx
    obtain ⟨w, hw⟩ := hy
    refine ⟨z + w, ?_⟩
    rw [← Weight.toLinear_apply, map_add, Weight.toLinear_apply, Weight.toLinear_apply, hz, hw]
    push_cast
    ring
  | smul n x _ hx =>
    obtain ⟨z, hz⟩ := hx
    refine ⟨n * z, ?_⟩
    rw [← Weight.toLinear_apply, map_zsmul, Weight.toLinear_apply, hz]
    push_cast
    simp

/-! ### Dominance along a root -/

/-- *A highest weight vector in the {lean}`α` direction has a natural coroot value.* If a nonzero
{lean}`v` is an eigenvector of the coroot $`\alpha^\vee` of a nonzero root {lean}`α`, of eigenvalue
{lean}`μ`, and is annihilated by the root space $`L_\alpha`, then {lean}`μ` is a natural number.

This is the step that turns the highest weight of a finite-dimensional irreducible into a dominant
integral weight, applied to each simple root in turn. Only the action of $`\alpha^\vee` on {lean}`v`
is constrained, and it is constrained by a genuine eigenvector equation, which is strictly stronger
than membership of a generalized weight space. -/
theorem exists_nat_of_lie_coroot_eq_smul_of_forall_rootSpace_lie_eq_zero {α : Weight K H L}
    (hα : α.IsNonZero) {μ : K} {v : M}
    (hv0 : v ≠ 0) (hv : ⁅((IsKilling.coroot α : H) : L), v⁆ = μ • v)
    (hve : ∀ e ∈ rootSpace H α, ⁅e, v⁆ = 0) :
    ∃ n : ℕ, μ = (n : K) := by
  obtain ⟨h, e, f, ht, he, hf⟩ := IsKilling.exists_isSl2Triple_of_weight_isNonZero hα
  have P : ht.HasPrimitiveVectorWith v μ :=
    { ne_zero := hv0
      lie_h := by rw [ht.h_eq_coroot hα he hf]; exact hv
      lie_e := hve e he }
  exact P.exists_nat

omit [FiniteDimensional K M] in
/-- *A highest weight vector in the {lean}`α` direction killed by a power of a lowering vector has a
natural coroot value*, in a module of any dimension. If a nonzero {lean}`v` is an eigenvector of the
coroot $`\alpha^\vee` of eigenvalue {lean}`μ`, is annihilated by the root space $`L_\alpha`, and a
power of a nonzero vector {lean}`f` of the root space $`L_{(-}\alpha_)` annihilates it, then
{lean}`μ` is a natural number. For a root {lean}`α`, the root space $`L_{(-}\alpha_)` is a line, so
{lean}`f` is a multiple of the lowering vector of an $`sl_2` triple through {lean}`α`, for which
{lean}`v` is primitive of weight {lean}`μ`; for $`\alpha = 0` the coroot vanishes and $`\mu = 0`.
The power of {lean}`f` replaces the finite-dimensionality asked for by
{name}`TauCeti.exists_nat_of_lie_coroot_eq_smul_of_forall_rootSpace_lie_eq_zero`. -/
theorem exists_nat_of_lie_coroot_eq_smul_of_pow_toEnd_eq_zero {α : Weight K H L} {μ : K} {v : M}
    (hv0 : v ≠ 0) (hv : ⁅((IsKilling.coroot α : H) : L), v⁆ = μ • v)
    (hve : ∀ e ∈ rootSpace H α, ⁅e, v⁆ = 0) {f : L} (hf : f ∈ rootSpace H ⇑(-α)) (hf0 : f ≠ 0)
    {k : ℕ} (hk : ((toEnd K L M f) ^ k) v = 0) :
    ∃ n : ℕ, μ = (n : K) := by
  by_cases hα : α.IsZero
  · rw [IsKilling.coroot_eq_zero_iff.mpr hα, ZeroMemClass.coe_zero, zero_lie, eq_comm,
      smul_eq_zero] at hv
    exact ⟨0, by rw [hv.resolve_right hv0, Nat.cast_zero]⟩
  obtain ⟨h, e, f₀, ht, he, hf₀⟩ := IsKilling.exists_isSl2Triple_of_weight_isNonZero hα
  -- the root space of `-α` is the line through `f`
  obtain ⟨c, rfl⟩ : ∃ c : K, c • f = f₀ := by
    have h₀ : f₀ ∈ (rootSpace H ⇑(-α)).toSubmodule := hf₀
    rw [IsKilling.toSubmodule_rootSpace_eq_span _ (Weight.IsNonZero.neg hα) f hf0 hf] at h₀
    exact Submodule.mem_span_singleton.mp h₀
  have P : ht.HasPrimitiveVectorWith v μ :=
    { ne_zero := hv0
      lie_h := by rw [ht.h_eq_coroot hα he hf₀]; exact hv
      lie_e := hve e he }
  refine P.exists_nat_of_pow_toEnd_f_eq_zero (k := k) ?_
  rw [map_smul, smul_pow, LinearMap.smul_apply, hk, smul_zero]

/-- *A lowest weight vector in the {lean}`α` direction has a non-positive coroot value.* If a
nonzero {lean}`v` is an eigenvector of the coroot $`\alpha^\vee` of a nonzero root {lean}`α`, of
eigenvalue {lean}`μ`, and is annihilated by the root space $`L_{(-}\alpha_)`, then {lean}`μ` is
minus a natural number. -/
theorem exists_nat_neg_of_lie_coroot_eq_smul_of_forall_rootSpace_neg_lie_eq_zero
    {α : Weight K H L} (hα : α.IsNonZero) {μ : K} {v : M}
    (hv0 : v ≠ 0) (hv : ⁅((IsKilling.coroot α : H) : L), v⁆ = μ • v)
    (hvf : ∀ f ∈ rootSpace H (-α), ⁅f, v⁆ = 0) :
    ∃ n : ℕ, μ = -(n : K) := by
  have hv' : ⁅((IsKilling.coroot (-α) : H) : L), v⁆ = (-μ) • v := by
    rw [IsKilling.coroot_neg]
    simp [hv]
  obtain ⟨n, hn⟩ :=
    exists_nat_of_lie_coroot_eq_smul_of_forall_rootSpace_lie_eq_zero (M := M) hα.neg hv0 hv' hvf
  exact ⟨n, by rw [← hn, neg_neg]⟩

/-- *A primitive vector of coroot weight zero is also killed in the negative direction.* If a vector
is annihilated by $`L_\alpha` and has eigenvalue zero under $`\alpha^\vee`, the finite-dimensional
$`sl_2` string through it stops immediately, so $`L_{(-}\alpha_)` also annihilates it. -/
theorem forall_rootSpace_neg_lie_eq_zero_of_lie_coroot_eq_zero_of_forall_rootSpace_lie_eq_zero
    {α : Weight K H L} {v : M}
    (hv : ⁅((IsKilling.coroot α : H) : L), v⁆ = 0)
    (hve : ∀ e ∈ rootSpace H α, ⁅e, v⁆ = 0) :
    ∀ f ∈ rootSpace H ((-α : Weight K H L) : H → K), ⁅f, v⁆ = 0 := by
  by_cases hv0 : v = 0
  · subst v
    simp
  by_cases hα : α.IsNonZero
  · obtain ⟨h, e, f, ht, he, hf⟩ := IsKilling.exists_isSl2Triple_of_weight_isNonZero hα
    have P : ht.HasPrimitiveVectorWith v (0 : K) :=
      { ne_zero := hv0
        lie_h := by rw [ht.h_eq_coroot hα he hf]; simpa only [zero_smul] using hv
        lie_e := hve e he }
    have hfv : ⁅f, v⁆ = 0 := by
      have := P.pow_toEnd_f_eq_zero_of_eq_nat (n := 0) (by simp)
      simpa using this
    have hspan := IsKilling.toSubmodule_rootSpace_eq_span (-α) hα.neg f ht.f_ne_zero hf
    intro f' hf'
    rw [← LieSubmodule.mem_toSubmodule, hspan, Submodule.mem_span_singleton] at hf'
    obtain ⟨c, rfl⟩ := hf'
    rw [smul_lie, hfv, smul_zero]
  · intro f hf
    apply hve f
    have hα0 : (α : H → K) = 0 := not_not.mp hα
    simpa only [Weight.coe_neg, hα0, neg_zero] using hf

/-- *A lowest-weight vector of coroot weight zero is also killed in the positive direction.* If a
vector is annihilated by $`L_{(-}\alpha_)` and has eigenvalue zero under $`\alpha^\vee`, the
finite-dimensional $`sl_2` string through it stops immediately, so $`L_\alpha` also annihilates it.
-/
theorem forall_rootSpace_lie_eq_zero_of_lie_coroot_eq_zero_of_forall_rootSpace_neg_lie_eq_zero
    {α : Weight K H L} {v : M}
    (hv : ⁅((IsKilling.coroot α : H) : L), v⁆ = 0)
    (hvf : ∀ f ∈ rootSpace H (-α), ⁅f, v⁆ = 0) :
    ∀ e ∈ rootSpace H (α : H → K), ⁅e, v⁆ = 0 := by
  have hcoe_neg : ((-IsKilling.coroot α : H) : L) = -((IsKilling.coroot α : H) : L) :=
    map_neg H.subtype (IsKilling.coroot α)
  have hv' : ⁅((IsKilling.coroot (-α) : H) : L), v⁆ = 0 := by
    rw [IsKilling.coroot_neg, hcoe_neg, neg_lie, hv, neg_zero]
  simpa only [Weight.coe_neg, neg_neg] using
    (forall_rootSpace_neg_lie_eq_zero_of_lie_coroot_eq_zero_of_forall_rootSpace_lie_eq_zero
      (M := M) (α := -α) hv' hvf)

end Split

/-- *A weight with positive coroot pairing can be lowered by that root.* In a finite-dimensional
module {lean}`M`, if {lean}`chi` is a weight of {lean}`M` whose pairing with the coroot of a root
{lean}`i` is an integer $`z \ge 1`, then $`\mathit{chi} - \alpha_i` is also a weight of {lean}`M`: a
nonzero vector of $`M_{\mathit{chi}}` cannot be annihilated by the negative root space
$`L_{-\alpha_i}`, since
{name}`TauCeti.exists_nat_neg_of_lie_coroot_eq_smul_of_forall_rootSpace_neg_lie_eq_zero` would then
force $`z \le 0`. -/
theorem genWeightSpace_sub_root_ne_bot_of_one_le [IsAlgClosed K] {chi : Dual K H}
    (hchi : genWeightSpace M (chi : H → K) ≠ ⊥) {i : H.root} {z : ℤ}
    (hz : chi ((IsKilling.rootSystem H).coroot i) = (z : K)) (hz1 : 1 ≤ z) :
    genWeightSpace M ((chi - (IsKilling.rootSystem H).root i : Dual K H) : H → K) ≠ ⊥ := by
  intro hbot
  have hwne : weightSpace M (chi : H → K) ≠ ⊥ := by rwa [← genWeightSpace_eq_weightSpace]
  obtain ⟨u, humem, hu0⟩ := (Submodule.ne_bot_iff _).mp
    (fun h ↦ hwne (by rwa [← LieSubmodule.toSubmodule_eq_bot]))
  have hcoroot : ⁅((IsKilling.coroot (i : Weight K H L) : H) : L), u⁆ = (z : K) • u := by
    have h := (mem_weightSpace (chi : H → K) u).mp humem (IsKilling.coroot (i : Weight K H L))
    rwa [LieSubalgebra.coe_bracket_of_module, ← IsKilling.rootSystem_coroot_apply, hz] at h
  have hkill : ∀ f ∈ rootSpace H (-(i : Weight K H L)), ⁅f, u⁆ = 0 := by
    intro f hf
    have hmem := mapsTo_toEnd_genWeightSpace_add_of_mem_rootSpace K L H M
      (-(i : Weight K H L)) (chi : H → K) hf (weightSpace_le_genWeightSpace M _ humem)
    have hfun : (-(i : Weight K H L) : H → K) + (chi : H → K) =
        ((chi - (IsKilling.rootSystem H).root i : Dual K H) : H → K) := by
      ext x
      simp [IsKilling.rootSystem_root_apply, sub_eq_add_neg, add_comm]
    rw [hfun, hbot] at hmem
    simpa using hmem
  obtain ⟨n, hn⟩ := exists_nat_neg_of_lie_coroot_eq_smul_of_forall_rootSpace_neg_lie_eq_zero
    (H.isNonZero_coe_root i) hu0 hcoroot hkill
  have hcast : (z : K) = ((-n : ℤ) : K) := by rw [hn, Int.cast_neg, Int.cast_natCast]
  have := Int.cast_injective hcast
  omega

end TauCeti
