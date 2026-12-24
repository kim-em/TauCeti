/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Normal.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.Polynomial.Dickson
import TauCeti.Algebra.Field.Basic
import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop
import TauCeti.FieldTheory.IntermediateField.ScalarTower
import scripts.DocRoles

set_option doc.verso true

/-!
# The quadratic character of $`k(x) / k(x + x^{-1})`

Let $`\Omega / k` be a field extension and $`x \in \Omega`. Every automorphism $`g` of $`\Omega`
fixing $`L = k(x + x^{-1})` sends $`x` to a root of $`X^2 - (x + x^{-1}) X + 1`, that is to $`x` or
to $`x^{-1}`. Recording which one gives a character
$`\delta : \operatorname{Aut}(\Omega / L) \to \{\pm 1\}` with $`g x = x^{\delta}(g)`. If $`x`
generates $`\Omega` over $`k`, then $`\Omega` has degree at most $`2` over $`L`, with equality
exactly when $`x \notin L`.

For a primitive $`n`-th root of unity $`\zeta`, this is the quadratic character of the real
cyclotomic data $`(k(\mu_n), k(\zeta + \zeta^{-1}), \delta)` of $`(k, n)`:

* The field $`k(\zeta + \zeta^{-1})` does not depend on the choice of $`\zeta`: for every $`n`-th
  root of unity $`\xi`, $`\xi + \xi^{-1}` is the value at $`\zeta + \zeta^{-1}` of a Dickson
  polynomial with integer coefficients.
* Every $`g` fixing $`k(\zeta + \zeta^{-1})` acts on all $`n`-th roots of unity as
  $`\xi \mapsto \xi^{\delta}(g)`. In particular, for a divisor $`d` of $`n`, it acts on the
  primitive $`d`-th root of unity $`\zeta^{n / d}` through the same sign $`\delta(g)`.
* The kernel of $`\delta` is the group of automorphisms fixing $`k(\zeta)`, and for a normal
  extension $`\Omega / k` the character $`\delta` is trivial exactly when
  $`\zeta \in k(\zeta + \zeta^{-1})`, that is when $`k(\zeta) = k(\zeta + \zeta^{-1})`.

Over a totally real base $`k`, $`k(\zeta + \zeta^{-1})` is the maximal real subfield of the CM field
$`k(\mu_n)`
({name (scope := "TauCeti.NumberTheory.NumberField.Cyclotomic.MaximalRealSubfield")}`IsPrimitiveRoot.toSubfield_adjoin_add_inv_eq_maximalRealSubfield`),
and $`\delta` is the character of this CM extension: for $`n > 2` it takes the value $`-1` at
complex conjugations
({name (scope := "TauCeti.NumberTheory.NumberField.ComplexConjugation.Cyclotomic")}`IsPrimitiveRoot.addInvCharacter_apply_eq_neg_one_of_isConj`).

## Main definitions

* {forward}`TauCeti.IntermediateField.addInvCharacter` applied to $`k` and $`x`: the character
  $`\delta` of $`\operatorname{Aut}(\Omega / k(x + x^{-1}))`.

## Main results

* {forward}`TauCeti.IntermediateField.aeval_sq_sub_add_inv_mul_add_one_eq_zero_iff`: for $`x \ne 0`,
  the roots of the quadratic $`X^2 - (x + x^{-1}) X + 1` over $`k(x + x^{-1})` are exactly $`x` and
  $`x^{-1}`.
* {forward}`TauCeti.IntermediateField.finrank_adjoin_add_inv_le_two`: if $`x` generates $`\Omega`
  over $`k`, then $`\Omega` has degree at most $`2` over $`k(x + x^{-1})`.
* {forward}`TauCeti.IntermediateField.finrank_adjoin_add_inv_eq_two_iff`: if $`x` generates
  $`\Omega` over $`k`, then $`\Omega` is quadratic over $`k(x + x^{-1})` exactly when
  $`x \notin k(x + x^{-1})`.
* {forward}`TauCeti.IntermediateField.pow_add_inv_pow_mem_adjoin_add_inv`:
  $`x^m + (x^m)^{-1} \in k(x + x^{-1})`.
* {forward}`IsPrimitiveRoot.adjoin_add_inv_eq`: $`k(\zeta + \zeta^{-1})` is the same for all
  primitive $`n`-th roots of unity $`\zeta`.
* {forward}`TauCeti.IntermediateField.apply_eq_zpow_addInvCharacter`: $`g x = x^{\delta}(g)`.
* {forward}`IsPrimitiveRoot.apply_eq_zpow_addInvCharacter`: $`g \xi = \xi^{\delta}(g)` for every
  $`n`-th root of unity $`\xi`.
* {forward}`TauCeti.IntermediateField.addInvCharacter_apply_eq_one_iff_forall_mem_adjoin`: the
  kernel of $`\delta` fixes $`k(x)` pointwise.
* {forward}`TauCeti.IntermediateField.addInvCharacter_eq_one_iff`: for $`\Omega / k` normal,
  $`\delta` is trivial exactly when $`x \in k(x + x^{-1})`.

## References

* B. V. Le Hung, _A geometric prime switch for elliptic curves over totally real and CM fields_,
  §3.2.
-/

public section

open IntermediateField Polynomial

namespace TauCeti.IntermediateField

variable (k : Type*) {Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]

/-- *The roots of $`X^2 - (x + x^{-1}) X + 1`.* For $`x \ne 0`, the quadratic
$`X^2 - (x + x^{-1}) X + 1 = (X - x) (X - x^{-1})` over $`k(x + x^{-1})` has exactly the roots
{lean}`x` and $`x^{-1}` in {lean}`Ω`. -/
theorem aeval_sq_sub_add_inv_mul_add_one_eq_zero_iff {x : Ω} (hx : x ≠ 0) (y : Ω) :
    aeval y (X ^ 2 - C ⟨x + x⁻¹, mem_adjoin_simple_self k _⟩ * X + 1 : k⟮x + x⁻¹⟯[X]) = 0 ↔
      y = x ∨ y = x⁻¹ := by
  have h : y ^ 2 - (x + x⁻¹) * y + 1 = (y - x) * (y - x⁻¹) := by
    field_simp
    ring
  simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, map_one,
    IntermediateField.algebraMap_apply, h, mul_eq_zero, sub_eq_zero]

/-- The quadratic $`X^2 - (x + x^{-1}) X + 1` of
{name}`aeval_sq_sub_add_inv_mul_add_one_eq_zero_iff`, packaged as a monic polynomial of degree at
most $`2` over $`k(x + x^{-1})` with roots {lean}`x` and $`x^{-1}`. -/
private theorem exists_monic_natDegree_le_two_aeval_add_inv_eq_zero {x : Ω} (hx : x ≠ 0) :
    ∃ p : k⟮x + x⁻¹⟯[X], p.Monic ∧ p.natDegree ≤ 2 ∧ aeval x p = 0 ∧ aeval x⁻¹ p = 0 :=
  ⟨_, by monicity!, by compute_degree,
    (aeval_sq_sub_add_inv_mul_add_one_eq_zero_iff k hx x).2 (.inl rfl),
    (aeval_sq_sub_add_inv_mul_add_one_eq_zero_iff k hx x⁻¹).2 (.inr rfl)⟩

variable {k} in
/-- If {lean}`x` generates {lean}`Ω` over {lean}`k`, then {lean}`Ω` has degree at most $`2` over
$`k(x + x^{-1})`: for $`x \ne 0`, {lean}`x` is a root of $`X^2 - (x + x^{-1}) X + 1`, and it
generates {lean}`Ω` over the larger field $`k(x + x^{-1})` as well. -/
theorem finrank_adjoin_add_inv_le_two {x : Ω} (hx : k⟮x⟯ = ⊤) :
    Module.finrank k⟮x + x⁻¹⟯ Ω ≤ 2 := by
  set F := k⟮x + x⁻¹⟯
  have htop : F⟮x⟯ = ⊤ := adjoin_eq_top_of_adjoin_eq_top k hx
  rcases eq_or_ne x 0 with rfl | hx0
  · exact (finrank_eq_one_of_adjoin_eq_top_of_mem_bot htop (zero_mem _)).trans_le one_le_two
  obtain ⟨p, hmonic, hdeg, hroot, -⟩ := exists_monic_natDegree_le_two_aeval_add_inv_eq_zero k hx0
  rw [← finrank_top', ← htop, adjoin.finrank ⟨_, hmonic, hroot⟩]
  exact (natDegree_le_of_dvd (minpoly.dvd F x hroot) hmonic.ne_zero).trans hdeg

variable {k} in
/-- If {lean}`x` generates {lean}`Ω` over {lean}`k`, then {lean}`Ω` is quadratic over
$`k(x + x^{-1})` exactly when {lean}`x` does not lie in $`k(x + x^{-1})`; otherwise
$`\Omega = k(x + x^{-1})`. -/
theorem finrank_adjoin_add_inv_eq_two_iff {x : Ω} (hx : k⟮x⟯ = ⊤) :
    Module.finrank k⟮x + x⁻¹⟯ Ω = 2 ↔ x ∉ k⟮x + x⁻¹⟯ := by
  set F := k⟮x + x⁻¹⟯
  have htop : F⟮x⟯ = ⊤ := adjoin_eq_top_of_adjoin_eq_top k hx
  refine ⟨fun h2 hmem ↦ ?_, fun hnot ↦ ?_⟩
  · have := finrank_eq_one_of_adjoin_eq_top_of_mem_bot htop
      (IntermediateField.mem_bot_iff_mem.2 hmem)
    omega
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hnot (zero_mem _)
  obtain ⟨p, hmonic, -, hroot, -⟩ := exists_monic_natDegree_le_two_aeval_add_inv_eq_zero k hx0
  have hint : IsIntegral F x := ⟨p, hmonic, hroot⟩
  have hpos : 0 < Module.finrank F Ω := by
    rw [← finrank_top', ← htop, adjoin.finrank hint]
    exact minpoly.natDegree_pos hint
  have hne : Module.finrank F Ω ≠ 1 := fun h1 ↦ hnot <| by
    refine IntermediateField.mem_bot_iff_mem.1 ?_
    rw [bot_eq_top_iff_finrank_eq_one.2 h1]
    exact mem_top
  have hle : Module.finrank F Ω ≤ 2 := finrank_adjoin_add_inv_le_two hx
  omega

/-- *Dickson's identity in $`k(x + x^{-1})`.* For every {lean}`m`, the element $`x^m + (x^m)^{-1}`
lies in $`k(x + x^{-1})`: it is the value at $`x + x^{-1}` of the Dickson polynomial $`D_m(X, 1)`.
-/
theorem pow_add_inv_pow_mem_adjoin_add_inv (x : Ω) (m : ℕ) :
    x ^ m + (x ^ m)⁻¹ ∈ k⟮x + x⁻¹⟯ := by
  rcases eq_or_ne x 0 with rfl | hx
  · rcases m.eq_zero_or_pos with rfl | hm
    · simpa using add_mem (one_mem k⟮(0 : Ω) + 0⁻¹⟯) (one_mem _)
    · simp [zero_pow hm.ne']
  have hD : aeval (x + x⁻¹) (dickson 1 (1 : k) m) = x ^ m + (x ^ m)⁻¹ := by
    rw [aeval_def, eval₂_eq_eval_map, map_dickson, map_one, ← inv_pow,
      dickson_one_one_eval_add_inv x x⁻¹ (mul_inv_cancel₀ hx)]
  rw [← hD]
  exact algebra_adjoin_le_adjoin k _ (aeval_mem_adjoin_singleton k (x + x⁻¹))

variable {k}

/-- An automorphism of {lean}`Ω` fixing $`k(x + x^{-1})` sends {lean}`x` to {lean}`x` or to
$`x^{-1}`. -/
theorem apply_eq_self_or_eq_inv {x : Ω} (g : Ω ≃ₐ[k⟮x + x⁻¹⟯] Ω) :
    g x = x ∨ g x = x⁻¹ := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact .inl (map_zero g)
  refine (add_inv_eq_add_inv_iff hx ((map_ne_zero g).2 hx)).1 ?_
  rw [← map_inv₀, ← map_add]
  exact g.commutes ⟨x + x⁻¹, mem_adjoin_simple_self k _⟩

variable (k) in
/-- *The quadratic character of $`k(x) / k(x + x^{-1})`.* An automorphism $`g` of {lean}`Ω` fixing
$`k(x + x^{-1})` sends {lean}`x` to $`x^{\delta}(g)` with $`\delta(g) = \pm1`
({forward}`apply_eq_zpow_addInvCharacter`); this defines a character $`\delta` of
$`\operatorname{Aut}(\Omega / k(x + x^{-1}))` with values in {lean}`ℤˣ` $`= \{\pm 1\}`.

For a primitive $`n`-th root of unity {lean}`x`, $`g` acts on every $`n`-th root of unity by
$`\xi \mapsto \xi^{\delta}(g)` ({forward}`IsPrimitiveRoot.apply_eq_zpow_addInvCharacter`). -/
noncomputable def addInvCharacter (x : Ω) : (Ω ≃ₐ[k⟮x + x⁻¹⟯] Ω) →* ℤˣ := by
  classical
  exact
  { toFun g := if g x = x then 1 else -1
    map_one' := by simp
    map_mul' g h := by
      rcases apply_eq_self_or_eq_inv h with hh | hh
      · simp [hh]
      rcases apply_eq_self_or_eq_inv g with hg | hg
      · simp [hh, hg]
      · simp only [AlgEquiv.mul_apply, hh, map_inv₀, hg, inv_inv, ↓reduceIte]
        split_ifs <;> simp }

variable {x : Ω} (g : Ω ≃ₐ[k⟮x + x⁻¹⟯] Ω)

@[simp]
theorem addInvCharacter_apply_eq_one_iff : addInvCharacter k x g = 1 ↔ g x = x := by
  classical
  simp only [addInvCharacter, MonoidHom.coe_mk, OneHom.coe_mk]
  split_ifs with h <;> simp [h, ← Units.val_inj]

@[simp]
theorem addInvCharacter_apply_eq_neg_one_iff : addInvCharacter k x g = -1 ↔ g x ≠ x :=
  Int.units_ne_iff_eq_neg.symm.trans (addInvCharacter_apply_eq_one_iff g).not

/-- *$`g x = x^{\delta}(g)`.* -/
theorem apply_eq_zpow_addInvCharacter : g x = x ^ (addInvCharacter k x g : ℤ) := by
  rcases Int.units_eq_one_or (addInvCharacter k x g) with h | h
  · rw [h, Units.val_one, zpow_one, ← addInvCharacter_apply_eq_one_iff, h]
  · rw [h, Units.val_neg, Units.val_one, zpow_neg_one]
    exact (apply_eq_self_or_eq_inv g).resolve_left
      ((addInvCharacter_apply_eq_neg_one_iff g).1 h)

/-- *The kernel of $`\delta` fixes $`k(x)`.* An automorphism fixing $`k(x + x^{-1})` has trivial
character exactly when it fixes every element of $`k(x)`. -/
theorem addInvCharacter_apply_eq_one_iff_forall_mem_adjoin :
    addInvCharacter k x g = 1 ↔ ∀ y ∈ k⟮x⟯, g y = y := by
  rw [addInvCharacter_apply_eq_one_iff]
  refine ⟨fun hg y hy ↦ ?_, fun h ↦ h x (mem_adjoin_simple_self k x)⟩
  -- `g` and the identity agree on the generator `x` of `k(x)`, hence on all of `k(x)`.
  have hext := adjoin_algHom_ext k
    (φ₁ := ((g : Ω →ₐ[k⟮x + x⁻¹⟯] Ω).restrictScalars k).comp k⟮x⟯.val) (φ₂ := k⟮x⟯.val)
    (by rintro _ rfl; exact hg)
  simpa using DFunLike.congr_fun hext ⟨y, hy⟩

/-- If {lean}`x` already lies in $`k(x + x^{-1})`, the character $`\delta` is trivial. -/
theorem addInvCharacter_eq_one_of_mem (hx : x ∈ k⟮x + x⁻¹⟯) : addInvCharacter k x = 1 :=
  MonoidHom.ext fun g ↦ (addInvCharacter_apply_eq_one_iff g).2 (g.commutes ⟨x, hx⟩)

/-- *$`\delta` is the character of $`k(x) / k(x + x^{-1})`.* For a normal extension $`\Omega / k`,
the character $`\delta` is trivial exactly when $`x \in k(x + x^{-1})`, that is when
$`k(x) = k(x + x^{-1})`. Otherwise {lean}`x` and $`x^{-1}` are the two roots of the minimal
polynomial $`X^2 - (x + x^{-1}) X + 1` of {lean}`x` over $`k(x + x^{-1})`, and an automorphism
exchanging them has character $`-1`. -/
theorem addInvCharacter_eq_one_iff [Normal k Ω] :
    addInvCharacter k x = 1 ↔ x ∈ k⟮x + x⁻¹⟯ := by
  refine ⟨fun h ↦ ?_, addInvCharacter_eq_one_of_mem⟩
  by_contra hx
  set L := k⟮x + x⁻¹⟯
  have := Normal.tower_top_of_normal k L Ω
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hx (zero_mem L)
  -- `x` and `x⁻¹` are roots of `p = X² - (x + x⁻¹) X + 1` over `L`.
  obtain ⟨p, hp, hpdeg, hroot, hroot'⟩ := exists_monic_natDegree_le_two_aeval_add_inv_eq_zero k hx0
  have hint : IsIntegral L x := ⟨p, hp, hroot⟩
  -- Since `x ∉ L`, the minimal polynomial of `x` over `L` has degree `2`, so it is `p`.
  have hmin : p = minpoly L x := by
    refine eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hp
      (minpoly.dvd L x hroot) ?_
    have h1 : (minpoly L x).natDegree ≠ 1 := fun h1 ↦ hx <| by
      obtain ⟨y, hy⟩ := minpoly.natDegree_eq_one_iff.1 h1
      rw [← hy]
      exact y.property
    have h0 := minpoly.natDegree_pos hint
    omega
  have hconj : minpoly L x = minpoly L x⁻¹ :=
    minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hint)
      (hmin ▸ hroot') (minpoly.monic hint)
  obtain ⟨g, hg⟩ := (Normal.minpoly_eq_iff_mem_orbit Ω).1 hconj.symm
  have hgx : g x = x⁻¹ := by simpa only [AlgEquiv.smul_def] using hg
  have hxx : x⁻¹ = x :=
    hgx.symm.trans ((addInvCharacter_apply_eq_one_iff g).1 (by rw [h, MonoidHom.one_apply]))
  rcases inv_eq_self₀.1 hxx with rfl | rfl | rfl
  · exact hx (neg_mem (one_mem L))
  · exact hx0 rfl
  · exact hx (one_mem L)

end TauCeti.IntermediateField

namespace IsPrimitiveRoot

open TauCeti.IntermediateField

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] {n : ℕ} {ζ : Ω}

/-- *$`k(\zeta + \zeta^{-1})` contains $`\xi + \xi^{-1}` for every {lean}`n`-th root of unity
{lean}`ξ`.* Writing $`\xi = \zeta^i`, the element $`\xi + \xi^{-1}` is a Dickson polynomial in
$`\zeta + \zeta^{-1}`. -/
theorem adjoin_add_inv_le [NeZero n] (hζ : IsPrimitiveRoot ζ n) {ξ : Ω} (hξ : ξ ^ n = 1) :
    k⟮ξ + ξ⁻¹⟯ ≤ k⟮ζ + ζ⁻¹⟯ := by
  obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hξ
  exact adjoin_simple_le_iff.2 (pow_add_inv_pow_mem_adjoin_add_inv k ζ i)

/-- *$`k(\zeta + \zeta^{-1})` does not depend on the primitive root {lean}`ζ`.* -/
theorem adjoin_add_inv_eq [NeZero n] (hζ : IsPrimitiveRoot ζ n) {ζ' : Ω}
    (hζ' : IsPrimitiveRoot ζ' n) : k⟮ζ' + ζ'⁻¹⟯ = k⟮ζ + ζ⁻¹⟯ :=
  le_antisymm (hζ.adjoin_add_inv_le hζ'.pow_eq_one) (hζ'.adjoin_add_inv_le hζ.pow_eq_one)

/-- *An automorphism fixing $`k(\zeta + \zeta^{-1})` acts on the {lean}`n`-th roots of unity by
$`\xi \mapsto \xi^{\delta}(g)`.* In particular, for a divisor $`d` of {lean}`n` it acts on the
primitive $`d`-th root of unity $`\zeta^{n / d}` through the same sign $`\delta(g)`. -/
theorem apply_eq_zpow_addInvCharacter [NeZero n] (hζ : IsPrimitiveRoot ζ n)
    (g : Ω ≃ₐ[k⟮ζ + ζ⁻¹⟯] Ω) {ξ : Ω} (hξ : ξ ^ n = 1) :
    g ξ = ξ ^ (addInvCharacter k ζ g : ℤ) := by
  obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hξ
  rw [map_pow, TauCeti.IntermediateField.apply_eq_zpow_addInvCharacter g, ← zpow_natCast,
    ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]

end IsPrimitiveRoot
