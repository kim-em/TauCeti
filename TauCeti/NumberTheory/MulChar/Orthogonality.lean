/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coset.Fiber
public import TauCeti.GroupTheory.FiniteAbelian.CharacterOrthogonality
public import TauCeti.NumberTheory.MulChar.Basic
public import TauCeti.NumberTheory.MulChar.Duality
import TauCeti.Algebra.Group.Units.PowEq
import TauCeti.RingTheory.RootsOfUnity.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Orthogonality relations for multiplicative characters

Let $`M` be a commutative monoid with finitely many units and $`R` a domain with enough roots of
unity, such as $`\mathbb{C}`. Mathlib's {name}`MulChar.sum_eq_zero_of_ne_one` and
{name}`MulChar.sum_one_eq_card_units` sum one character over a finite $`M` (Tau Ceti's
{name}`MulChar.sum_eq_ite` joins them), and Mathlib's
{name (scope := "Mathlib.NumberTheory.DirichletCharacter.Orthogonality")}`DirichletCharacter.sum_characters_eq`
sums all Dirichlet characters at one point. Tau Ceti's {name}`CommGroup.sum_monoidHom_apply_eq_ite`,
{name}`CommGroup.sum_inv_mul_monoidHom_apply_eq_ite` and {name}`CommGroup.sum_inv_smul_sum_smul` sum
the characters (monoid homomorphisms from $`G` to $`R^x`) of a finite commutative group. This file
states these sums for the characters {name}`MulChar` from $`M` to $`R`, through
{name}`MulChar.equivToUnitHom`, in the forms that character sums over a finite field use.

The characters trivial on a subgroup $`H` of $`M^x` are the characters of $`M^x / H`. If $`H` has
finite index, there are finitely many of them, and their values at a unit $`u` sum to the index of
$`H` if $`u \in H` and to zero otherwise. This needs enough roots of unity in $`R` only for the
exponent of $`M^x / H`, and it holds also when $`M^x` is infinite. When the type {name}`MulChar`
from $`M` to $`R` is finite, the same sum is a sum over a filter of all characters. For the subgroup
of $`d`-th powers, the characters trivial on $`H` are the characters $`\chi` with $`\chi^d = 1`, and
the sum is the number of $`d`-th roots of $`u` in $`M^x`; for a finite field and $`d \ne 0` this
gives the classical count of solutions of $`y^d = c`.

Throughout, a cardinality or an index on the right of an identity is a natural number cast into the
coefficient ring $`R`. In positive characteristic the identities determine these numbers only modulo
the characteristic; with values in $`\mathbb{C}` they are exact counts.

## Main results

* {forward}`Subgroup.sum_subtype_mulChar_apply_eq_ite`: for $`H` of finite index, the values at a
  unit $`u` of the characters trivial on $`H` sum to the cast of $`[M^x : H]` if $`u \in H` and to
  zero otherwise. The sum is over the subtype of these characters, which is finite
  ({forward}`Subgroup.finite_subtype_mulChar`).
* {forward}`Subgroup.sum_filter_mulChar_apply_eq_ite`: the same sum as a filter of a finite type
  {name}`MulChar` from $`M` to $`R`.
The next four results need enough roots of unity in $`R` for the exponent of $`M^x`.

* {forward}`TauCeti.sum_mulChar_apply_eq_ite`: $`\sum_\chi \chi(a)` is the cast of $`\# M^x` if
  $`a = 1` and zero otherwise.
* {forward}`Units.sum_inv_mul_mulChar_apply_eq_ite`: for a unit $`v`,
  $`\sum_\chi \chi^{-1}(v) \cdot \chi(a)` is the cast of $`\# M^x` if $`a = v` and zero otherwise.
* {forward}`TauCeti.card_units_mul_apply_eq_sum_mulChar_units`: the Fourier expansion of a function
  $`\varphi` on $`M^x`,
  $`\# M^x \cdot \varphi(u) = \sum_\chi \chi(u) \sum_{y \in M^x} \varphi(y) \chi^{-1}(y)`.
* {forward}`TauCeti.card_units_mul_apply_eq_sum_mulChar`: the same expansion for a function
  $`\varphi` on a finite $`M`, with the inner sum over all $`y \in M`.

Over a field $`K` with enough roots of unity for the exponent of $`M^x`, the cast of $`\# M^x` is
nonzero ({name}`TauCeti.natCast_card_ne_zero_of_hasEnoughRootsOfUnity`).

* {forward}`TauCeti.apply_eq_inv_card_units_mul_sum_mulChar_units` and
  {forward}`TauCeti.apply_eq_inv_card_units_mul_sum_mulChar`: the normalized expansions
  $`\varphi(u) = (\# M^x)^{-1} \sum_\chi \chi(u) \sum_y \varphi(y) (\chi(y))^{-1}`, for $`\varphi`
  on $`M^x` with $`y \in M^x`, and for $`\varphi` on a finite $`M` with $`y \in M`.
* {forward}`TauCeti.sum_filter_mulChar_pow_eq_one_apply_eq_card_pow_eq`: the values at a unit $`u`
  of the characters $`\chi` with $`\chi^d = 1` sum to the cast of the number of $`y \in M^x` with
  $`y^d = u`.
* {forward}`TauCeti.sum_comp_pow_eq_sum_filter_mulChar`: a sum of a function on $`d`-th powers in
  the units is the sum of its twists by the characters of order dividing $`d`.
* {forward}`TauCeti.sum_filter_mulChar_pow_eq_apply_eq_sum_filter_pow_eq`: with enough roots of
  unity for the exponent of $`M^x`, the values at $`a` of the characters $`\chi` with
  $`\chi^d = \rho` sum to $`\sum_{x^d = a} \rho x`, for a character $`\rho` of a finite $`M` and
  every $`a \in M`.
* {forward}`TauCeti.card_pow_eq_eq_one_add_sum_filter_mulChar`: for a finite field $`F`, $`d \ne 0`,
  and a coefficient domain with enough roots of unity for the exponent of $`F^x / (F^x)^d`, the cast
  of the number of solutions of $`y^d = c` in $`F` is $`1 + \sum_{\chi^d = 1, \chi \ne 1} \chi c`,
  also at $`c = 0`. It holds for every finite commutative group with zero.
-/

public section

open Finset

variable {M R : Type*} [CommMonoid M] [Finite Mˣ] [CommRing R] [IsDomain R]
  [Fintype (MulChar M R)]

namespace Subgroup

omit [Finite Mˣ] [Fintype (MulChar M R)] in
/-- A subgroup of finite index has finitely many characters trivial on it, since they are the
characters of the finite group $`M^x / H`. -/
instance finite_subtype_mulChar (H : Subgroup Mˣ) [Finite (Mˣ ⧸ H)] :
    Finite {χ : MulChar M R // ∀ h ∈ H, χ h = 1} :=
  Finite.of_equiv _ (MulChar.subtypeTrivialOnEquivQuotientToUnitHom H).symm

omit [Finite Mˣ] [Fintype (MulChar M R)] in
/-- *Orthogonality for the characters trivial on a subgroup.* For a subgroup {lean}`H` of $`M^x` of
finite index, the values at a unit {lean}`u` of the characters trivial on {lean}`H` sum to the cast
of the index of {lean}`H` if $`u \in H` and to zero otherwise. The sum is over the subtype of these
characters, so $`M^x` and {lean}`MulChar M R` can be infinite. These characters are the characters
of $`M^x / H`, so this is {name}`CommGroup.sum_monoidHom_apply_eq_ite` on $`M^x / H`, and {lean}`R`
needs enough roots of unity only for the exponent of $`M^x / H`. -/
@[simp]
theorem sum_subtype_mulChar_apply_eq_ite (H : Subgroup Mˣ) [Finite (Mˣ ⧸ H)]
    [HasEnoughRootsOfUnity R (Monoid.exponent (Mˣ ⧸ H))] (u : Mˣ) [Decidable (u ∈ H)]
    [Fintype {χ : MulChar M R // ∀ h ∈ H, χ h = 1}] :
    ∑ χ : {χ : MulChar M R // ∀ h ∈ H, χ h = 1}, (χ : MulChar M R) u =
      if u ∈ H then (H.index : R) else 0 := by
  classical
  rw [Fintype.sum_equiv (MulChar.subtypeTrivialOnEquivQuotientToUnitHom H) _
      (fun ψ ↦ (ψ (u : Mˣ ⧸ H) : R))
      fun χ ↦ (MulChar.subtypeTrivialOnEquivQuotientToUnitHom_apply H χ u).symm,
    CommGroup.sum_monoidHom_apply_eq_ite]
  simp only [QuotientGroup.eq_one_iff, index_eq_card]

omit [Finite Mˣ] in
/-- *Orthogonality for the characters trivial on a subgroup, as a filtered sum.* For a finite type
{lean}`MulChar M R` and a subgroup {lean}`H` of $`M^x` of finite index, the values at a unit
{lean}`u` of the characters trivial on {lean}`H` sum to the cast of the index of {lean}`H` if
$`u \in H` and to zero otherwise. This is {name}`Subgroup.sum_subtype_mulChar_apply_eq_ite` with the
sum over a filter of all characters. -/
@[simp]
theorem sum_filter_mulChar_apply_eq_ite (H : Subgroup Mˣ) [Finite (Mˣ ⧸ H)]
    [HasEnoughRootsOfUnity R (Monoid.exponent (Mˣ ⧸ H))] (u : Mˣ) [Decidable (u ∈ H)]
    [DecidablePred fun χ : MulChar M R ↦ ∀ h ∈ H, χ h = 1] :
    ∑ χ : MulChar M R with ∀ h ∈ H, χ h = 1, χ u = if u ∈ H then (H.index : R) else 0 := by
  rw [sum_subtype (univ.filter fun χ : MulChar M R ↦ ∀ h ∈ H, χ h = 1)
    (p := fun χ : MulChar M R ↦ ∀ h ∈ H, χ h = 1) (fun χ ↦ by simp) fun χ ↦ χ u]
  exact sum_subtype_mulChar_apply_eq_ite H u

end Subgroup

namespace TauCeti

open MulChar

section Ambient

variable [HasEnoughRootsOfUnity R (Monoid.exponent Mˣ)]

/-- *Orthogonality for the characters at a point.* With enough roots of unity in {lean}`R` for the
exponent of $`M^x`, the values at {lean}`a` of all characters of {lean}`M` sum to the cast of
$`\# M^x` if $`a = 1` and to zero otherwise. At a unit this is
{name}`CommGroup.sum_monoidHom_apply_eq_ite` for the characters of $`M^x`; at a nonunit every term
is zero. -/
@[simp]
theorem sum_mulChar_apply_eq_ite (a : M) [Decidable (a = 1)] :
    ∑ χ : MulChar M R, χ a = if a = 1 then (Nat.card Mˣ : R) else 0 := by
  classical
  by_cases ha : IsUnit a
  · obtain ⟨u, rfl⟩ := ha
    -- Transport the column orthogonality of the characters `Mˣ →* Rˣ` along `equivToUnitHom`.
    rw [Fintype.sum_equiv equivToUnitHom _ (fun φ : Mˣ →* Rˣ ↦ (φ u : R)) fun χ ↦ by simp,
      CommGroup.sum_monoidHom_apply_eq_ite]
    simp [Units.val_eq_one]
  · rw [ite_eq_right (by rintro rfl; exact ha isUnit_one)]
    exact sum_eq_zero fun χ _ ↦ χ.map_nonunit ha

/-- *Tagged orthogonality for the characters.* With enough roots of unity in {lean}`R` for the
exponent of $`M^x`, for a unit {lean}`v` and $`a \in M` the sum
$`\sum_\chi \chi^{-1}(v) \cdot \chi(a)` over all characters is the cast of $`\# M^x` if $`a = v` and
zero otherwise. Each term is $`\chi(v^{-1} \cdot a)`, so this is
{name}`TauCeti.sum_mulChar_apply_eq_ite` at $`v^{-1} \cdot a`.
-/
@[simp]
theorem _root_.Units.sum_inv_mul_mulChar_apply_eq_ite (v : Mˣ) (a : M) [Decidable (a = v)] :
    ∑ χ : MulChar M R, χ⁻¹ v * χ a = if a = v then (Nat.card Mˣ : R) else 0 := by
  classical
  have hterm (χ : MulChar M R) : χ⁻¹ v * χ a = χ (↑v⁻¹ * a) := by
    rw [map_mul, inv_apply_coe]
  simp_rw [hterm, sum_mulChar_apply_eq_ite, Units.inv_mul_eq_one, eq_comm (a := (v : M))]

omit [Finite Mˣ] in
/-- *The Fourier expansion on $`M^x`.* With enough roots of unity in {lean}`R` for the exponent of
$`M^x`, for a function {lean}`φ` on $`M^x` and a unit {lean}`u`,
$`\# M^x \cdot \varphi(u) = \sum_\chi \chi(u) \sum_y \varphi(y) \chi^{-1}(y)`, with the inner sum
over $`y \in M^x`. This is {name}`CommGroup.sum_inv_smul_sum_smul` for the characters of $`M^x`,
reindexed by $`\chi \mapsto \chi^{-1}`. -/
theorem card_units_mul_apply_eq_sum_mulChar_units [Fintype Mˣ] (φ : Mˣ → R) (u : Mˣ) :
    (Nat.card Mˣ : R) * φ u = ∑ χ : MulChar M R, χ u * ∑ y : Mˣ, φ y * χ⁻¹ y := by
  rw [← smul_eq_mul, ← CommGroup.sum_inv_smul_sum_smul φ u]
  refine Fintype.sum_equiv (equivToUnitHom.symm.trans (Equiv.inv _)) _ _ fun ψ ↦ ?_
  simp [inv_apply_coe, mul_comm]

omit [Finite Mˣ] in
/-- *The Fourier expansion on $`M^x` of a function on {lean}`M`.* With enough roots of unity in
{lean}`R` for the exponent of $`M^x`, for a function {lean}`φ` on a finite commutative monoid
{lean}`M` and a unit {lean}`u`,
$`\# M^x \cdot \varphi(u) = \sum_\chi \chi(u) \sum_y \varphi(y) \chi^{-1}(y)`, with the inner sum
over all $`y \in M`. The terms at nonunits $`y` vanish, since $`\chi^{-1} y = 0` there, so this is
{name}`card_units_mul_apply_eq_sum_mulChar_units` for the restriction of {lean}`φ` to $`M^x`. -/
theorem card_units_mul_apply_eq_sum_mulChar [Fintype M] (φ : M → R) (u : Mˣ) :
    (Nat.card Mˣ : R) * φ u = ∑ χ : MulChar M R, χ u * ∑ y, φ y * χ⁻¹ y := by
  classical
  rw [card_units_mul_apply_eq_sum_mulChar_units (fun y : Mˣ ↦ φ y) u]
  refine sum_congr rfl fun χ _ ↦ congrArg (χ u * ·) ?_
  refine Fintype.sum_of_injective _ Units.val_injective _ _ (fun y hy ↦ ?_) fun _ ↦ rfl
  rw [χ⁻¹.map_nonunit fun h ↦ hy ⟨h.unit, h.unit_spec⟩, mul_zero]

end Ambient

section Normalized

variable {K : Type*} [Field K] [HasEnoughRootsOfUnity K (Monoid.exponent Mˣ)]

omit [Finite Mˣ] in
/-- *The normalized Fourier expansion on $`M^x`.* Over a field {lean}`K` with enough roots of unity
for the exponent of $`M^x`, such as $`\mathbb{C}`, a function {lean}`φ` on $`M^x` satisfies
$`\varphi(u) = (\# M^x)^{-1} \sum_\chi \chi(u) \sum_y \varphi(y) (\chi(y))^{-1}` for every unit
{lean}`u`, with the inner sum over $`y \in M^x`. Such a field has {lean}`(Nat.card Mˣ : K) ≠ 0`. -/
theorem apply_eq_inv_card_units_mul_sum_mulChar_units [Fintype (MulChar M K)] [Fintype Mˣ]
    (φ : Mˣ → K) (u : Mˣ) :
    φ u = (Nat.card Mˣ : K)⁻¹ * ∑ χ : MulChar M K, χ u * ∑ y : Mˣ, φ y * (χ y)⁻¹ := by
  simp_rw [← inv_apply_eq_inv']
  rw [← card_units_mul_apply_eq_sum_mulChar_units,
    inv_mul_cancel_left₀ (natCast_card_ne_zero_of_hasEnoughRootsOfUnity K)]

omit [Finite Mˣ] in
/-- *The normalized Fourier expansion on $`M^x` of a function on {lean}`M`.* Over a field {lean}`K`
with enough roots of unity for the exponent of $`M^x`, such as $`\mathbb{C}`, a function {lean}`φ`
on a finite commutative monoid {lean}`M` satisfies
$`\varphi(u) = (\# M^x)^{-1} \sum_\chi \chi(u) \sum_y \varphi(y) (\chi(y))^{-1}` for every unit
{lean}`u`, with the inner sum over all $`y \in M`. Such a field has {lean}`(Nat.card Mˣ : K) ≠ 0`.
-/
theorem apply_eq_inv_card_units_mul_sum_mulChar [Fintype (MulChar M K)] [Fintype M]
    (φ : M → K) (u : Mˣ) :
    φ u = (Nat.card Mˣ : K)⁻¹ * ∑ χ : MulChar M K, χ u * ∑ y, φ y * (χ y)⁻¹ := by
  simp_rw [← inv_apply_eq_inv']
  rw [← card_units_mul_apply_eq_sum_mulChar,
    inv_mul_cancel_left₀ (natCast_card_ne_zero_of_hasEnoughRootsOfUnity K)]

end Normalized

/-- *Counting {lean}`d`-th roots.* The values at a unit {lean}`u` of the characters $`\chi` with
$`\chi^d = 1` sum to the cast of the number of $`y \in M^x` with $`y^d = u`. The coefficient domain
needs enough roots of unity for the exponent of the quotient of $`M^x` by its {lean}`d`-th powers.
-/
theorem sum_filter_mulChar_pow_eq_one_apply_eq_card_pow_eq (d : ℕ)
    [HasEnoughRootsOfUnity R (Monoid.exponent (Mˣ ⧸ (powMonoidHom d : Mˣ →* Mˣ).range))]
    (u : Mˣ) [DecidablePred fun χ : MulChar M R ↦ χ ^ d = 1] :
    ∑ χ : MulChar M R with χ ^ d = 1, χ u = (Nat.card {y : Mˣ // y ^ d = u} : R) := by
  classical
  set f : Mˣ →* Mˣ := powMonoidHom d
  have hfilter : (univ.filter fun χ : MulChar M R ↦ χ ^ d = 1) =
      univ.filter fun χ : MulChar M R ↦ ∀ h ∈ f.range, χ h = 1 := by
    ext χ
    simp [f, pow_eq_one_iff_forall_mem_range_apply_eq_one]
  -- The `d`-th roots of `u` form the fiber of `f` over `u`.
  have hcard : Nat.card {y : Mˣ // y ^ d = u} = if u ∈ f.range then Nat.card f.ker else 0 := by
    have h := f.natCard_fiber_eq_ite u
    simp only [f, powMonoidHom_apply] at h
    rw [h]
    exact if_congr (by rw [← MonoidHom.coe_range, SetLike.mem_coe]) rfl rfl
  rw [hfilter, Subgroup.sum_filter_mulChar_apply_eq_ite, hcard, Subgroup.index_range]
  split_ifs <;> simp

omit [Finite Mˣ] in
/-- Summing a function on {lean}`d`-th powers in the units is the sum of its twists by the
multiplicative characters of order dividing {lean}`d`. -/
theorem sum_comp_pow_eq_sum_filter_mulChar [Fintype Mˣ] (d : ℕ)
    [HasEnoughRootsOfUnity R (Monoid.exponent (Mˣ ⧸ (powMonoidHom d : Mˣ →* Mˣ).range))]
    [DecidablePred fun χ : MulChar M R ↦ χ ^ d = 1] (φ : Mˣ → R) :
    ∑ z : Mˣ, φ (z ^ d) = ∑ χ : MulChar M R with χ ^ d = 1, ∑ x : Mˣ, χ x * φ x := by
  classical
  calc
    _ = ∑ x : Mˣ, ∑ _ : {z : Mˣ // z ^ d = x}, φ x := by
      rw [← Fintype.sum_fiberwise (fun z : Mˣ ↦ z ^ d) (fun z ↦ φ (z ^ d))]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
      exact congrArg φ z.property
    _ = ∑ x : Mˣ, (∑ χ : MulChar M R with χ ^ d = 1, χ x) * φ x := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [sum_filter_mulChar_pow_eq_one_apply_eq_card_pow_eq]
      simp [Nat.card_eq_fintype_card]
    _ = _ := by simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]

/-- *Twisted sums over {lean}`d`-th roots.* With enough roots of unity in {lean}`R` for the exponent
of $`M^x`, for a character {lean}`ρ` of a finite commutative monoid {lean}`M`, $`d : \mathbb{N}` and
$`a \in M`, the values at {lean}`a` of the characters $`\chi` with $`\chi^d = \rho` sum to
$`\sum_{x^d = a} \rho x`. For $`\rho = 1` and a unit {lean}`a` the right side counts the
{lean}`d`-th roots of {lean}`a` in $`M^x`. At a nonunit {lean}`a` both sides vanish. -/
theorem sum_filter_mulChar_pow_eq_apply_eq_sum_filter_pow_eq [Fintype M] [DecidableEq M]
    [HasEnoughRootsOfUnity R (Monoid.exponent Mˣ)] (ρ : MulChar M R) (d : ℕ) (a : M)
    [DecidablePred fun χ : MulChar M R ↦ χ ^ d = ρ] :
    ∑ χ : MulChar M R with χ ^ d = ρ, χ a = ∑ x : M with x ^ d = a, ρ x := by
  classical
  by_cases ha : IsUnit a
  swap
  · -- Every `χ a` vanishes, and so does `ρ x` for every `d`-th root `x` of `a`.
    rw [sum_eq_zero fun χ _ ↦ χ.map_nonunit ha]
    refine (sum_eq_zero fun x hx ↦ ρ.map_nonunit fun hx' ↦ ha ?_).symm
    rw [← (mem_filter.1 hx).2]
    exact hx'.pow d
  obtain ⟨u, rfl⟩ := ha
  -- Reindex by `ψ = χ⁻¹`: `χ ^ d = ρ` if and only if `ρ * ψ ^ d = 1`.
  have hreindex : ∑ χ : MulChar M R with χ ^ d = ρ, χ u =
      ∑ ψ : MulChar M R with ρ * ψ ^ d = 1, ψ⁻¹ u := by
    refine (sum_equiv (Equiv.inv _) (fun ψ ↦ ?_) fun ψ _ ↦ rfl).symm
    simp only [mem_filter, mem_univ, true_and, Equiv.inv_apply, inv_pow]
    rw [mul_eq_one_iff_eq_inv, eq_comm]
  have hsum (ψ : MulChar M R) :
      ∑ x : M, ρ x * ψ (x ^ d) = if ρ * ψ ^ d = 1 then (Nat.card Mˣ : R) else 0 := by
    rw [← MulChar.sum_eq_ite]
    refine sum_congr rfl fun x _ ↦ ?_
    by_cases hx : IsUnit x
    · obtain ⟨v, rfl⟩ := hx
      rw [MulChar.mul_apply, MulChar.pow_apply_coe, map_pow]
    · rw [ρ.map_nonunit hx, zero_mul, (ρ * ψ ^ d).map_nonunit hx]
  refine mul_left_cancel₀ (natCast_card_ne_zero_of_hasEnoughRootsOfUnity R (G := Mˣ)) ?_
  rw [hreindex]
  calc (Nat.card Mˣ : R) * ∑ ψ : MulChar M R with ρ * ψ ^ d = 1, ψ⁻¹ u
      = ∑ ψ : MulChar M R, ψ⁻¹ u * ∑ x : M, ρ x * ψ (x ^ d) := by
        rw [mul_sum]
        simp_rw [hsum, mul_ite, mul_zero, ← sum_filter]
        exact sum_congr rfl fun ψ _ ↦ mul_comm _ _
    _ = ∑ x : M, ρ x * ∑ ψ : MulChar M R, ψ⁻¹ u * ψ (x ^ d) := by
        simp_rw [mul_sum]
        conv_lhs => rw [sum_comm]
        exact sum_congr rfl fun x _ ↦ sum_congr rfl fun ψ _ ↦ by ring
    _ = (Nat.card Mˣ : R) * ∑ x : M with x ^ d = ↑u, ρ x := by
        simp_rw [Units.sum_inv_mul_mulChar_apply_eq_ite, mul_ite, mul_zero, ← sum_filter]
        rw [mul_sum]
        exact sum_congr rfl fun x _ ↦ mul_comm _ _

section GroupWithZero

variable {F : Type*} [CommGroupWithZero F] [Finite F] [Fintype (MulChar F R)]

/-- *The number of solutions of $`y^d = c` in a finite field.* Let {lean}`F` be a finite field, or
more generally a finite commutative group with zero, and let the coefficient domain have enough
roots of unity for the exponent of the quotient of $`F^x` by its {lean}`d`-th powers. For $`d \ne 0`
and every $`c \in F`, the cast of the number of solutions is $`1 + \sum \chi`, the sum over the
nontrivial characters $`\chi` with $`\chi^d = 1` at {lean}`c`. At $`c = 0` both sides are $`1`:
every character, the trivial one included, vanishes at $`0`. -/
theorem card_pow_eq_eq_one_add_sum_filter_mulChar {d : ℕ} (hd : d ≠ 0)
    [HasEnoughRootsOfUnity R (Monoid.exponent (Fˣ ⧸ (powMonoidHom d : Fˣ →* Fˣ).range))] (c : F)
    [DecidablePred fun χ : MulChar F R ↦ χ ^ d = 1 ∧ χ ≠ 1] :
    (Nat.card {y : F // y ^ d = c} : R) = 1 + ∑ χ : MulChar F R with χ ^ d = 1 ∧ χ ≠ 1, χ c := by
  classical
  by_cases hc : c = 0
  · subst hc
    have : Nat.card {y : F // y ^ d = 0} = 1 := by
      rw [Nat.card_eq_one_iff_exists]
      exact ⟨⟨0, zero_pow hd⟩, fun y ↦ Subtype.ext ((pow_eq_zero_iff hd).mp y.property)⟩
    rw [this, Nat.cast_one, left_eq_add]
    exact sum_eq_zero fun χ _ ↦ χ.map_zero
  · lift c to Fˣ using IsUnit.mk0 c hc
    have hsplit := add_sum_erase (univ.filter fun χ : MulChar F R ↦ χ ^ d = 1)
      (fun χ ↦ χ (c : F)) (by simp : (1 : MulChar F R) ∈ _)
    rw [← filter_ne', filter_filter, one_apply_coe,
      sum_filter_mulChar_pow_eq_one_apply_eq_card_pow_eq] at hsplit
    -- The solutions in `F` are units, so they are the solutions in `Fˣ`.
    rw [Units.natCard_pow_eq_val hd, ← hsplit]
    -- The two sides differ only in the decidability instance of the filter.
    congr

end GroupWithZero

end TauCeti
