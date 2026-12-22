/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.HighestWeight.Maximal
import TauCeti.Algebra.Lie.Presentation.Serre.Killing
import TauCeti.Algebra.Lie.ToEndPow
import TauCeti.Algebra.Lie.Weights.Eigenvector
import scripts.DocRoles

set_option doc.verso true

/-!
# The integrability relation of a highest weight module

Let $`L` be a finite-dimensional Lie algebra with non-degenerate Killing form over a field of
characteristic zero, $`H` a splitting Cartan subalgebra, $`b` a base of its root system, and $`v` a
highest weight vector of weight $`\mathit{lam}` in a module $`M`. Fix a simple root $`\alpha_i` and
suppose the highest weight is _integral along it_, $`\mathit{lam}(\alpha_i^\vee) = n` for a natural
number $`n`. This file proves the *integrability relation*: the vector

$`w = f_i^{n + 1} \cdot v`

obtained by lowering $`v` to degree $`n + 1` in its $`\alpha_i`-string is again a highest weight
vector, of weight $`\mathit{lam} - (n + 1) \alpha_i`, as soon as it is nonzero. Consequently it _is_
zero whenever $`M` is irreducible: an irreducible module has highest weight vectors of only one
weight.

The relation is the mechanism by which dominance makes a highest weight module small. In the Verma
module $`M(\mathit{lam})` the vector $`w` is nonzero, for a nonzero lowering vector $`f_i`, and the
submodule it generates is then a proper submodule, hence one contained in the maximal submodule that
the irreducible quotient $`L(\mathit{lam})` divides out; in $`L(\mathit{lam})` the vector itself
vanishes. This relation on the highest-weight generator is the first step toward proving local
nilpotence along every simple root. The vanishing is proved here for every irreducible highest
weight module, which is what $`L(\mathit{lam})` will be.

## The argument

A nonzero $`H`-eigenvector annihilated by the root spaces of the simple roots is a highest weight
vector, so three facts have to be checked about $`w`.

* *$`H` acts through $`\mathit{lam} - (n + 1) \alpha_i`.* Lowering by a root vector of $`-\alpha_i`
  subtracts $`\alpha_i` from the weight, one step at a time; this is
  {name}`TauCeti.lie_pow_toEnd_eq_smul_of_mem_rootSpace`, an induction on the number of steps out of
  the Leibniz rule.
* *The root space of $`\alpha_i` annihilates $`w`.* This is the rank-one statement, and it is
  exactly Mathlib's {name}`IsSl2Triple.HasPrimitiveVectorWith.lie_e_pow_succ_toEnd_f`: raising
  $`f_i^{k + 1} v` returns $`(k + 1)(n - k)` times $`f_i^k v`, which vanishes at $`k = n`. Both root
  spaces are lines, so the normalized triple of $`\alpha_i` computes the whole of them.
* *The root space of every other simple root $`\alpha_j` annihilates $`w`.* The difference of two
  distinct simple roots is not a root, so a root vector of $`\alpha_j` commutes with $`f_i`; it
  passes through $`f_i^{n + 1}` and annihilates $`v`.

## Main results

* {forward}`TauCeti.IsHighestWeightVector.pow_toEnd_of_ne_zero`: *the integrability relation*, that
  $`f_i^{n + 1} v` is a highest weight vector of weight $`\mathit{lam} - (n + 1) \alpha_i` when it
  is nonzero.
* {forward}`TauCeti.pow_toEnd_mem_maximalSubmodule_of_isHighestWeightVector_of_lieSpan_eq_top`: it
  lies in the maximal submodule of a highest weight module, so it dies in the irreducible quotient.
* {forward}`TauCeti.pow_toEnd_eq_zero_of_isHighestWeightVector_of_isIrreducible`: in an irreducible
  highest weight module it is therefore zero.

## References

* J. E. Humphreys, _Introduction to Lie Algebras and Representation Theory_, GTM 9, §21.2 and
  §21.4.
-/

public section

namespace TauCeti

open LieAlgebra LieModule Module

universe u v w

variable {K : Type u} {L : Type v} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  {M : Type w} [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]

/-! ### The integrability relation -/

variable {b : (IsKilling.rootSystem H).Base} {lam : Dual K H} {v : M}

omit [LieModule K L M] in
/-- A highest weight vector of weight {lean}`lam` is a primitive vector, of eigenvalue
$`\mathit{lam}(\alpha^\vee)`, for an $`sl_2`-triple $`(h, e, f)` with {lean}`e` in the root space of
a positive root $`\alpha` and {lean}`f` in that of $`-\alpha`. -/
theorem IsHighestWeightVector.hasPrimitiveVectorWith (hv : IsHighestWeightVector b lam v)
    {i : H.root} (hi : i ∈ posRoots (IsKilling.rootSystem H) b) {h e f : L}
    (ht : IsSl2Triple h e f) (he : e ∈ rootSpace H ((i : Weight K H L) : H → K))
    (hf : f ∈ rootSpace H ((-(i : Weight K H L) : Weight K H L) : H → K)) :
    ht.HasPrimitiveVectorWith v (lam ((IsKilling.rootSystem H).coroot i)) :=
  { ne_zero := hv.ne_zero
    lie_h := by
      rw [ht.h_eq_coroot (H.isNonZero_coe_root i) he hf, IsKilling.rootSystem_coroot_apply]
      exact hv.lie_eq_smul _
    lie_e := hv.lie_eq_zero_of_mem_rootSpace hi he }

/-- The rank-one half of the integrability relation: for a positive root $`\alpha_i` along which the
highest weight is integral, the root space of $`\alpha_i` annihilates $`f_i^{n + 1} v`.

The $`sl_2` triple of $`\alpha_i` makes {lean}`v` a primitive vector of eigenvalue {lean}`n`, and
Mathlib's {name}`IsSl2Triple.HasPrimitiveVectorWith.lie_e_pow_succ_toEnd_f` evaluates the raising
operator on the lowered vectors; the coefficient $`(n + 1)(n - n)` vanishes. Since both root spaces
are lines, one normalized triple computes the bracket for every choice of raising and lowering
vector. -/
theorem lie_pow_toEnd_eq_zero_of_isHighestWeightVector (hv : IsHighestWeightVector b lam v)
    {i : H.root} (hi : i ∈ posRoots (IsKilling.rootSystem H) b) {n : ℕ}
    (hn : lam ((IsKilling.rootSystem H).coroot i) = (n : K))
    {e f : L} (he : e ∈ rootSpace H ((i : Weight K H L) : H → K))
    (hf : f ∈ rootSpace H ((-(i : Weight K H L) : Weight K H L) : H → K)) :
    ⁅e, ((toEnd K L M f) ^ (n + 1)) v⁆ = 0 := by
  have hα : (i : Weight K H L).IsNonZero := H.isNonZero_coe_root i
  obtain ⟨h₀, e₀, f₀, ht, he₀, hf₀⟩ := IsKilling.exists_isSl2Triple_of_weight_isNonZero hα
  have hP := hv.hasPrimitiveVectorWith hi ht he₀ hf₀
  rw [hn] at hP
  -- the two root spaces are the lines spanned by the members of the triple
  obtain ⟨c, rfl⟩ : ∃ c : K, c • e₀ = e := by
    have := IsKilling.toSubmodule_rootSpace_eq_span (i : Weight K H L) hα e₀ ht.e_ne_zero he₀
    exact Submodule.mem_span_singleton.mp (this ▸ he)
  obtain ⟨d, rfl⟩ : ∃ d : K, d • f₀ = f := by
    have := IsKilling.toSubmodule_rootSpace_eq_span (-(i : Weight K H L)) hα.neg f₀
      ht.f_ne_zero hf₀
    exact Submodule.mem_span_singleton.mp (this ▸ hf)
  have hzero : ⁅e₀, ((toEnd K L M f₀) ^ (n + 1)) v⁆ = 0 := by
    rw [hP.lie_e_pow_succ_toEnd_f n]
    simp
  rw [map_smul, smul_pow, LinearMap.smul_apply, smul_lie, lie_smul, hzero, smul_zero, smul_zero]

/-- *The integrability relation.* Let {lean}`v` be a highest weight vector of weight {lean}`lam`,
let $`\alpha_i` be a simple root with $`\mathit{lam}(\alpha_i^\vee) = n` a natural number, and let
{lean}`f` lie in the root space of $`-\alpha_i`. If $`f^{n + 1} v` is nonzero, it is a highest
weight vector of weight $`\mathit{lam} - (n + 1) \alpha_i`. -/
theorem IsHighestWeightVector.pow_toEnd_of_ne_zero (hv : IsHighestWeightVector b lam v)
    {i : H.root} (hi : i ∈ b.support) {n : ℕ}
    (hn : lam ((IsKilling.rootSystem H).coroot i) = (n : K)) {f : L}
    (hf : f ∈ rootSpace H ((-(i : Weight K H L) : Weight K H L) : H → K))
    (hw : ((toEnd K L M f) ^ (n + 1)) v ≠ 0) :
    IsHighestWeightVector b (lam - (n + 1) • (IsKilling.rootSystem H).root i)
      (((toEnd K L M f) ^ (n + 1)) v) := by
  refine isHighestWeightVector_of_forall_mem_support hw (fun x ↦ ?_) fun j hj x hx ↦ ?_
  · rw [lie_pow_toEnd_eq_smul_of_mem_rootSpace (chi := (lam : H → K))
      (fun y ↦ hv.lie_eq_smul y) hf (n + 1) x]
    congr 1
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, IsKilling.rootSystem_root_apply,
      Weight.toLinear_apply, Weight.coe_neg, Pi.neg_apply, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one]
    ring
  rcases eq_or_ne j i with rfl | hji
  · exact lie_pow_toEnd_eq_zero_of_isHighestWeightVector hv
      (support_subset_posRoots (IsKilling.rootSystem H) b hi) hn hx hf
  · -- distinct simple roots differ by no root, so the root vectors of `αⱼ` commute with `f`
    have hxf : ⁅x, f⁆ = 0 := lie_eq_zero_of_mem_rootSpace_of_base b (i := ⟨j, hj⟩)
      (j := ⟨i, hi⟩) (fun h ↦ hji (congrArg Subtype.val h)) hx (by simpa using hf)
    rw [lie_pow_toEnd_of_lie_eq_zero hxf, hv.lie_eq_zero_of_mem_rootSpace
      (support_subset_posRoots (IsKilling.rootSystem H) b hj) hx, map_zero]

/-! ### Vanishing in the irreducible quotient -/

/-- A weight is not obtained from itself by subtracting a positive multiple of a root. -/
private theorem ne_sub_nsmul_root (lam : Dual K H) (i : H.root) (n : ℕ) :
    lam ≠ lam - (n + 1) • (IsKilling.rootSystem H).root i := fun heq => by
  have : HasUniqueDiv (Dual K H) := .of_isTorsionFree K _
  exact (IsKilling.rootSystem H).ne_zero i
    ((nsmul_eq_zero_iff_right n.succ_ne_zero).mp (sub_eq_self.mp heq.symm))

/-- *The lowered vector dies in the irreducible quotient.* In a highest weight module of weight
{lean}`lam` generated by {lean}`v`, the vector $`f_i^{n + 1} v` lies in the maximal submodule
{name}`TauCeti.maximalSubmodule`, so it maps to $`0` in the irreducible quotient.

If it is nonzero it is a highest weight vector of weight $`\mathit{lam} - (n + 1) \alpha_i`, so the
submodule it generates cannot be everything: a module is a highest weight module for at most one
weight. The maximal submodule of a highest weight module is its greatest proper submodule, so that
submodule lies inside it. -/
theorem pow_toEnd_mem_maximalSubmodule_of_isHighestWeightVector_of_lieSpan_eq_top
    (hv : IsHighestWeightVector b lam v) (hgen : LieSubmodule.lieSpan K L {v} = ⊤)
    {i : H.root} (hi : i ∈ b.support) {n : ℕ}
    (hn : lam ((IsKilling.rootSystem H).coroot i) = (n : K))
    {f : L} (hf : f ∈ rootSpace H ((-(i : Weight K H L) : Weight K H L) : H → K)) :
    ((toEnd K L M f) ^ (n + 1)) v ∈ maximalSubmodule H M lam := by
  rcases eq_or_ne (((toEnd K L M f) ^ (n + 1)) v) 0 with hzero | hw
  · rw [hzero]
    exact zero_mem _
  have hhw := hv.pow_toEnd_of_ne_zero hi hn hf hw
  have hproper : LieSubmodule.lieSpan K L {((toEnd K L M f) ^ (n + 1)) v} ≠ ⊤ := fun htop =>
    ne_sub_nsmul_root lam i n (eq_of_isHighestWeightVector_of_lieSpan_eq_top hv hgen hhw htop)
  exact (le_maximalSubmodule_iff_ne_top_of_isHighestWeightVector_of_lieSpan_eq_top hv
    hgen).mpr hproper (LieSubmodule.subset_lieSpan rfl)

/-- *The integrability relation in an irreducible highest weight module.* If {lean}`M` is
irreducible with highest weight vector {lean}`v` of weight {lean}`lam`, and
$`\mathit{lam}(\alpha_i^\vee) = n` is a natural number, then $`f_i^{n + 1} v = 0`.

This is the integrability relation on the highest-weight generator. Were the lowered vector nonzero
it would be a highest weight vector of weight $`\mathit{lam} - (n + 1) \alpha_i`, and an irreducible
module carries highest weight vectors of only one weight
({name}`TauCeti.IsHighestWeightVector.unique_of_isIrreducible`). -/
theorem pow_toEnd_eq_zero_of_isHighestWeightVector_of_isIrreducible
    [LieModule.IsIrreducible K L M] (hv : IsHighestWeightVector b lam v) {i : H.root}
    (hi : i ∈ b.support) {n : ℕ} (hn : lam ((IsKilling.rootSystem H).coroot i) = (n : K))
    {f : L} (hf : f ∈ rootSpace H ((-(i : Weight K H L) : Weight K H L) : H → K)) :
    ((toEnd K L M f) ^ (n + 1)) v = 0 := by
  by_contra hw
  exact ne_sub_nsmul_root lam i n (hv.unique_of_isIrreducible (hv.pow_toEnd_of_ne_zero hi hn hf hw))

end TauCeti
