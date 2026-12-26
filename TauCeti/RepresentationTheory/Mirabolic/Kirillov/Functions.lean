/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.RepresentationTheory.Subrepresentation
public import Mathlib.Topology.Algebra.Support
public import TauCeti.GroupTheory.SpecificGroups.Affine.Padic
public import TauCeti.LinearAlgebra.End.Exp
public import TauCeti.NumberTheory.Padics.UnitsCharacter
public import TauCeti.RepresentationTheory.Intertwining
public import TauCeti.RepresentationTheory.Subrepresentation
import Mathlib.NumberTheory.Padics.ProperSpace
import TauCeti.NumberTheory.Padics.PadicNumbers
import scripts.DocRoles

set_option doc.verso true

/-!
# Kirillov function spaces of the mirabolic group

Let $`P = P(\mathbb{Q}_p)` be the mirabolic group of matrices
$`\begin{pmatrix} a & b \\ 0 & 1 \end{pmatrix}`, realised as the affine group
{name}`TauCeti.AffineGroup` of $`\mathbb{Q}_p` ({name}`Padic` at $`p` in Lean), and let
$`\Gamma = \mathbb{Z}_p^x`. Let $`X` be an $`L`-module with an $`L`-linear action $`\sigma` of
$`\Gamma`. A function $`\varphi : \mathbb{Q}_p^x \to X` is $`\Gamma`-equivariant when
$`\varphi(a x) = \sigma_a(\varphi(x))` for $`a \in \mathbb{Z}_p^x`. Following Dospinescu and Le
Bras, put

* $`\operatorname{LP}(\mathbb{Q}_p^x, X)^{\Gamma}` ({forward}`Representation.kirillovFunctions`
  applied to σ): the $`\Gamma`-equivariant functions whose support has compact closure in
  $`\mathbb{Q}_p`, so that $`0` may be a limit point of the support;
* $`\operatorname{LP}_c(\mathbb{Q}_p^x, X)^{\Gamma}`
  ({forward}`Representation.compactKirillovFunctions` applied to σ): those with compact support in
  $`\mathbb{Q}_p^x`.

Since $`\mathbb{Q}_p^x = \bigcup_j p^j \mathbb{Z}_p^x`, a $`\Gamma`-equivariant function is
determined by its values at the powers $`p^j`, and every family of values occurs
({forward}`Representation.kirillovExtension`). The first condition says that these values vanish for
$`j \ll 0`, the second that only finitely many are nonzero, so that evaluation identifies
$`\operatorname{LP}_c(\mathbb{Q}_p^x, X)^{\Gamma}` with $`\bigoplus_{j \in \mathbb{Z}} X`.

The group $`P` acts on functions through an action $`\tau` of the additive group of $`\mathbb{Q}_p`
on $`X`, by
$`\left(\begin{pmatrix} a & b \\ 0 & 1 \end{pmatrix} \varphi\right)(x) = \tau(b x)(\varphi(a x))`
({forward}`Representation.kirillovAction` applied to τ). When $`\tau` is compatible with $`\sigma`,
in the sense that $`\sigma_a \tau(y) = \tau(a y) \sigma_a`, both function spaces are $`P`-stable. In
the Kirillov model of a representation of $`\operatorname{GL}_2(\mathbb{Q}_p)`, $`X` is a module
over $`L_{\infty}[[t]]` with a semilinear action of $`\Gamma` on which $`t` is locally nilpotent,
and $`\tau(y) = \varepsilon(y) e^{t y}` for the additive character $`\varepsilon` of $`\mathbb{Q}_p`
attached to a compatible system of $`p`-power roots of unity; the exponential is a finite sum at
each vector ({forward}`AddChar.kirillovTwist`).

Under this action $`u(b) = \begin{pmatrix} 1 & b \\ 0 & 1 \end{pmatrix}` multiplies the value at
$`x` by $`\varepsilon(b x) e^{t b x}`. The character $`\varepsilon` is trivial on $`\mathbb{Z}_p`,
and $`\varepsilon(p^{-1}) - 1` is a unit of $`L_{\infty}[[t]]`, since $`\varepsilon(p^{-1})` is a
primitive $`p`-th root of unity. Hence a function fixed by every $`u(b)` is zero, and a function is
fixed by the open subgroup $`u(p^N \mathbb{Z}_p)` exactly when $`t` kills its values and it vanishes
outside the ball of radius $`p^N`. On a function with values killed by $`t`, $`u(b)` multiplies the
value at $`x` by $`\varepsilon(b x)` alone, as in the smooth Kirillov model.

## Main definitions

* {forward}`Representation.kirillovFunctions` applied to σ and
  {forward}`Representation.compactKirillovFunctions` applied to σ: the spaces
  $`\operatorname{LP}(\mathbb{Q}_p^x, X)^{\Gamma} \supseteq \operatorname{LP}_c(\mathbb{Q}_p^x, X)^{\Gamma}`.
* {forward}`Representation.kirillovExtension` applied to σ and f: the $`\Gamma`-equivariant function
  with value $`f(j)` at $`p^j`.
* {forward}`Representation.compactKirillovFunctionsEquiv` applied to σ: evaluation at the powers of
  $`p`, $`\operatorname{LP}_c(\mathbb{Q}_p^x, X)^{\Gamma} \simeq \bigoplus_{j \in \mathbb{Z}} X`.
* {forward}`Representation.kirillovAction` applied to τ: the action
  $`\varphi \mapsto (x \mapsto \tau(b x)(\varphi(a x)))` of $`P` on all functions
  $`\mathbb{Q}_p^x \to X`, defined for the affine group of any commutative ring.
* {forward}`Representation.kirillovSubrep` and {forward}`Representation.compactKirillovSubrep`: the
  two function spaces as subrepresentations of {forward}`Representation.kirillovAction` applied to
  τ.
* {forward}`Representation.kirillovMap` and {forward}`Representation.compactKirillovMap`: the
  $`P`-equivariant maps induced by a map of coefficients commuting with $`\sigma` and $`\tau`.
* {forward}`AddChar.kirillovTwist` applied to $`\varepsilon`, $`t` and a nilpotence hypothesis:
  the action $`y \mapsto \varepsilon(y) e^{t y}` of $`\mathbb{Q}_p` (or of any commutative
  semiring $`F` with an additive character $`\varepsilon`) on a module over $`K` on which
  $`t \in K` is locally nilpotent.

## Main results

* {forward}`Representation.kirillovExtension_eq`: a $`\Gamma`-equivariant function is the
  equivariant extension of its values at the powers of $`p`; hence
  {forward}`Representation.ext_of_mem_kirillovFunctions`.
* {forward}`Representation.support_kirillovExtension`: the support of an equivariant extension is
  the union of the shells $`p^j \mathbb{Z}_p^x` with $`f j \ne 0`.
* {forward}`Representation.mem_kirillovFunctions_iff_bddBelow` and
  {forward}`Representation.mem_compactKirillovFunctions_iff_finite`: the support conditions in terms
  of the values $`\varphi (p^j)`.
* {forward}`Representation.compactKirillovFunctions_lt_kirillovFunctions`:
  $`\operatorname{LP}_c \subsetneq \operatorname{LP}` when $`X \ne 0`.
* {forward}`Representation.compactKirillovSubrep_le_kirillovSubrep`:
  $`\operatorname{LP}_c \subseteq \operatorname{LP}` is an inclusion of $`P`-representations.
* {forward}`AddChar.kirillovTwist_apply_eq_sum`: $`\varepsilon(y) e^{t y}` is the truncated
  exponential series at a vector killed by $`t^k`.
* {forward}`AddChar.apply_kirillovTwist_apply`: $`\varepsilon(y) e^{t y}` is compatible with a
  $`\Gamma`-action that multiplies $`t` and the argument of $`\varepsilon` by the cyclotomic
  character, so it defines the action of $`P` on $`\operatorname{LP}` and $`\operatorname{LP}_c`;
  {forward}`AddChar.map_kirillovTwist_apply`: it commutes with linear maps over $`K`.
* {forward}`AddChar.kirillovTwist_apply_eq_self_iff_smul_eq_zero`: if $`\varepsilon(y) = 1` and $`y`
  is a unit, $`\varepsilon(y) e^{t y}` fixes exactly the vectors killed by $`t`;
  {forward}`AddChar.eq_zero_of_kirillovTwist_apply_eq_self`: if $`\varepsilon(y) - 1` is a unit, it
  fixes only $`0`.
* {forward}`AddChar.eq_zero_of_sum_kirillovTwist_pow_apply_eq_zero`: if $`\sum_i \varepsilon(y_i)`
  is a unit, every power of $`\sum_i \varepsilon(y_i) e^{t y_i}` is injective;
  {forward}`AddChar.sum_kirillovTwist_pow_apply_eq_zero`: if $`\sum_i \varepsilon(y_i) = 0`, then
  $`\left(\sum_i \varepsilon(y_i) e^{t y_i}\right)^k` kills the vectors killed by $`t^k`.
* {forward}`Representation.sum_kirillovAction_inl_pow_apply`: a polynomial
  $`\left(\sum_i u(b_i)\right)^k` in the unipotent elements acts on the value at $`x` by
  $`\left(\sum_i \tau(b_i x)\right)^k`;
  {forward}`Representation.kirillovAction_padicPhi_zpow_apply`: $`\operatorname{diag}(p^m, 1)` acts
  by $`x \mapsto \varphi(p^m x)`.
* {forward}`Representation.eq_zero_of_forall_kirillovAction_inl_eq_self`: no nonzero function is
  fixed by the whole unipotent subgroup $`u(\mathbb{Q}_p)`, once some $`\tau(y)` fixes no nonzero
  vector.
* {forward}`Representation.forall_kirillovAction_inl_eq_self_iff`: for $`\varepsilon` trivial on
  $`\mathbb{Z}_p` with $`\varepsilon(p^{-1}) - 1` a unit, the functions fixed by
  $`u(p^N \mathbb{Z}_p)` are those with values killed by $`t` that vanish for $`\|x\| > p^N`; hence
  ({forward}`Representation.exists_forall_kirillovAction_inl_eq_self_iff`) a function with bounded
  support, such as one in $`\operatorname{LP}(\mathbb{Q}_p^x, X)^{\Gamma}`, is fixed by an open
  subgroup of $`u(\mathbb{Q}_p)` exactly when $`t` kills its values.

## References

* G. Dospinescu, A.-C. Le Bras, *Revêtements du demi-plan de Drinfeld et correspondance de
  Langlands p-adique*, Ann. of Math. 186 (2017), §7.3.
* P. Colmez, _Représentations de $`\operatorname{GL}_2(\mathbb{Q}_p)` et
  $`(\varphi, \Gamma)`-modules_, Astérisque 330 (2010), §VI.
-/

public noncomputable section

open Function Multiplicative SemidirectProduct TauCeti

namespace Representation

variable {p : ℕ} [Fact p.Prime] {L X : Type*} [CommSemiring L] [AddCommMonoid X] [Module L X]

/-! # $`\Gamma`-equivariant functions on $`\mathbb{Q}_p^x` -/

section Functions

variable (σ : Representation L ℤ_[p]ˣ X)

/-- *The space $`\operatorname{LP}(\mathbb{Q}_p^x, X)^{\Gamma}`.* The functions
$`\varphi : \mathbb{Q}_p^x \to X` with $`\varphi(a x) = \sigma_a(\varphi(x))` for
$`a \in \mathbb{Z}_p^x` whose support has compact closure in $`\mathbb{Q}_p`; $`0` may be a limit
point of the support. -/
def kirillovFunctions : Submodule L (ℚ_[p]ˣ → X) where
  carrier := {φ | (∀ (a : ℤ_[p]ˣ) (x : ℚ_[p]ˣ), φ (padicIntUnitsInclusion p a * x) = σ a (φ x)) ∧
    IsCompact (closure (((↑) : ℚ_[p]ˣ → ℚ_[p]) '' support φ))}
  zero_mem' := ⟨fun _ _ ↦ by simp, by simp⟩
  add_mem' {φ ψ} hφ hψ := ⟨fun a x ↦ by simp [hφ.1 a x, hψ.1 a x],
    (hφ.2.union hψ.2).closure_of_subset <| ((Set.image_mono (support_add φ ψ)).trans
      (Set.image_union _ _ _).subset).trans (Set.union_subset_union subset_closure subset_closure)⟩
  smul_mem' c φ hφ := ⟨fun a x ↦ by simp [hφ.1 a x],
    hφ.2.closure_of_subset <| (Set.image_mono (support_const_smul_subset c φ)).trans
      subset_closure⟩

/-- *The space $`\operatorname{LP}_c(\mathbb{Q}_p^x, X)^{\Gamma}`.* The functions
$`\varphi : \mathbb{Q}_p^x \to X` with $`\varphi(a x) = \sigma_a(\varphi(x))` for
$`a \in \mathbb{Z}_p^x` with compact support in $`\mathbb{Q}_p^x`. -/
def compactKirillovFunctions : Submodule L (ℚ_[p]ˣ → X) where
  carrier := {φ | (∀ (a : ℤ_[p]ˣ) (x : ℚ_[p]ˣ), φ (padicIntUnitsInclusion p a * x) = σ a (φ x)) ∧
    HasCompactSupport φ}
  zero_mem' := ⟨fun _ _ ↦ by simp, HasCompactSupport.zero⟩
  add_mem' {φ ψ} hφ hψ := ⟨fun a x ↦ by simp [hφ.1 a x, hψ.1 a x], hφ.2.add hψ.2⟩
  smul_mem' c φ hφ := ⟨fun a x ↦ by simp [hφ.1 a x], hφ.2.mono (support_const_smul_subset c φ)⟩

variable {σ}

/-- Membership in $`\operatorname{LP}(\mathbb{Q}_p^x, X)^{\Gamma}`: $`\Gamma`-equivariance and
compact closure of the support in $`\mathbb{Q}_p`. -/
theorem mem_kirillovFunctions_iff {φ : ℚ_[p]ˣ → X} :
    φ ∈ σ.kirillovFunctions ↔
      (∀ (a : ℤ_[p]ˣ) (x : ℚ_[p]ˣ), φ (padicIntUnitsInclusion p a * x) = σ a (φ x)) ∧
        IsCompact (closure (((↑) : ℚ_[p]ˣ → ℚ_[p]) '' support φ)) :=
  Iff.rfl

/-- Membership in $`\operatorname{LP}_c(\mathbb{Q}_p^x, X)^{\Gamma}`: $`\Gamma`-equivariance and
compact support in $`\mathbb{Q}_p^x`. -/
theorem mem_compactKirillovFunctions_iff {φ : ℚ_[p]ˣ → X} :
    φ ∈ σ.compactKirillovFunctions ↔
      (∀ (a : ℤ_[p]ˣ) (x : ℚ_[p]ˣ), φ (padicIntUnitsInclusion p a * x) = σ a (φ x)) ∧
        HasCompactSupport φ :=
  Iff.rfl

variable (σ) in
/-- *The equivariant extension of shell values.* The $`\Gamma`-equivariant function on
$`\mathbb{Q}_p^x` with value $`f(j)` at $`p^j`: it sends $`x = p^{v(x)} u`, $`u \in \mathbb{Z}_p^x`,
to $`\sigma_u (f (v(x)))`. -/
def kirillovExtension (f : ℤ → X) (x : ℚ_[p]ˣ) : X :=
  σ (padicUnitPart p x) (f (x : ℚ_[p]).valuation)

theorem kirillovExtension_apply (f : ℤ → X) (x : ℚ_[p]ˣ) :
    σ.kirillovExtension f x = σ (padicUnitPart p x) (f (x : ℚ_[p]).valuation) :=
  (rfl)

/-- The equivariant extension of {lean}`f` takes the value {lean}`f j` at $`p^j`. -/
@[simp]
theorem kirillovExtension_padicPrimeUnit_zpow (f : ℤ → X) (j : ℤ) :
    σ.kirillovExtension f (padicPrimeUnit p ^ j) = f j := by
  simp [kirillovExtension_apply]

/-- The equivariant extension is $`\Gamma`-equivariant. -/
@[simp]
theorem kirillovExtension_padicIntUnitsInclusion_mul (f : ℤ → X) (a : ℤ_[p]ˣ) (x : ℚ_[p]ˣ) :
    σ.kirillovExtension f (padicIntUnitsInclusion p a * x) = σ a (σ.kirillovExtension f x) := by
  rw [kirillovExtension_apply, kirillovExtension_apply, valuation_coe_padicIntUnitsInclusion_mul,
    map_mul, padicUnitPart_padicIntUnitsInclusion, map_mul, _root_.mul_apply_eq_comp]

/-- *A $`\Gamma`-equivariant function is determined by its values at the powers of {lean}`p`.* It is
the equivariant extension of the family $`\varphi (p^j)`. -/
theorem kirillovExtension_eq {φ : ℚ_[p]ˣ → X}
    (hφ : ∀ (a : ℤ_[p]ˣ) (x : ℚ_[p]ˣ), φ (padicIntUnitsInclusion p a * x) = σ a (φ x)) :
    σ.kirillovExtension (fun j ↦ φ (padicPrimeUnit p ^ j)) = φ := funext fun x ↦ by
  have := hφ (padicUnitPart p x) (padicPrimeUnit p ^ (x : ℚ_[p]).valuation)
  rwa [mul_comm, padicPrimeUnit_zpow_mul_padicIntUnitsInclusion_padicUnitPart, eq_comm] at this

/-- Two functions in $`\operatorname{LP}(\mathbb{Q}_p^x, X)^{\Gamma}` with the same values at the
powers of {lean}`p` are equal. -/
theorem ext_of_mem_kirillovFunctions {φ ψ : ℚ_[p]ˣ → X} (hφ : φ ∈ σ.kirillovFunctions)
    (hψ : ψ ∈ σ.kirillovFunctions)
    (h : ∀ j : ℤ, φ (padicPrimeUnit p ^ j) = ψ (padicPrimeUnit p ^ j)) :
    φ = ψ := by
  rw [← kirillovExtension_eq (mem_kirillovFunctions_iff.1 hφ).1,
    ← kirillovExtension_eq (mem_kirillovFunctions_iff.1 hψ).1, funext h]

/-- The support of the equivariant extension of {lean}`f` consists of the shells
$`p^j \mathbb{Z}_p^x` with $`f j \ne 0`. -/
theorem support_kirillovExtension (f : ℤ → X) :
    support (σ.kirillovExtension f) = (fun x : ℚ_[p]ˣ ↦ (x : ℚ_[p]).valuation) ⁻¹' support f := by
  ext x
  rw [mem_support, Set.mem_preimage, mem_support, kirillovExtension_apply, not_iff_not]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, map_zero]⟩
  rw [← inv_self_apply σ (padicUnitPart p x) (f _), h, map_zero]

/-- The equivariant extension of {lean}`f` lies in $`\operatorname{LP}(\mathbb{Q}_p^x, X)^{\Gamma}`
exactly when $`f(j) = 0` for $`j \ll 0`. -/
theorem kirillovExtension_mem_kirillovFunctions_iff (f : ℤ → X) :
    σ.kirillovExtension f ∈ σ.kirillovFunctions ↔ BddBelow (support f) := by
  have hp : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  refine ⟨fun h ↦ ?_, fun ⟨N, hN⟩ ↦
    mem_kirillovFunctions_iff.2 ⟨kirillovExtension_padicIntUnitsInclusion_mul f, ?_⟩⟩
  · -- The values `‖p ^ j‖ = p ^ (-j)` on the support are bounded, so `j` is bounded below.
    obtain ⟨R, hR⟩ := (mem_kirillovFunctions_iff.1 h).2.isBounded.exists_norm_le
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt R hp
    refine ⟨-n, fun j hj ↦ le_of_not_gt fun hjn ↦ ?_⟩
    have hmem : ((padicPrimeUnit p ^ j : ℚ_[p]ˣ) : ℚ_[p]) ∈
        ((↑) : ℚ_[p]ˣ → ℚ_[p]) '' support (σ.kirillovExtension f) :=
      ⟨_, by simpa using hj, rfl⟩
    have hle := hR _ (subset_closure hmem)
    rw [Units.val_zpow_eq_zpow_val, coe_padicPrimeUnit, Padic.norm_p_zpow] at hle
    have hlt : (p : ℝ) ^ (n : ℤ) < (p : ℝ) ^ (-j) := zpow_lt_zpow_right₀ hp (by omega)
    rw [zpow_natCast] at hlt
    linarith
  · -- The support lies in the closed ball of radius `p ^ (-N)`.
    refine (isCompact_closedBall (0 : ℚ_[p]) ((p : ℝ) ^ (-N))).closure_of_subset ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_closedBall_zero_iff, Padic.norm_eq_zpow_neg_valuation x.ne_zero]
    exact zpow_le_zpow_right₀ hp.le (neg_le_neg (hN ((support_kirillovExtension f).subset hx)))

/-- The equivariant extension of {lean}`f` lies in
$`\operatorname{LP}_c(\mathbb{Q}_p^x, X)^{\Gamma}` exactly when {lean}`f` has finite support. -/
theorem kirillovExtension_mem_compactKirillovFunctions_iff (f : ℤ → X) :
    σ.kirillovExtension f ∈ σ.compactKirillovFunctions ↔ (support f).Finite := by
  refine ⟨fun h ↦ ?_, fun h ↦
    mem_compactKirillovFunctions_iff.2 ⟨kirillovExtension_padicIntUnitsInclusion_mul f, ?_⟩⟩
  · -- The valuation is continuous with discrete values, so it takes finitely many values on the
    -- compact support.
    refine (((mem_compactKirillovFunctions_iff.1 h).2.isCompact.image
      Padic.continuous_valuation_units).finite_of_discrete).subset
      fun j hj ↦ ⟨padicPrimeUnit p ^ j, subset_tsupport _ (by simpa using hj), by simp⟩
  · -- The support lies in the finite union of the compact shells `p^j ℤ_pˣ`, `f j ≠ 0`.
    refine HasCompactSupport.intro (K := ⋃ j ∈ support f,
      Set.range fun u ↦ padicPrimeUnit p ^ j * padicIntUnitsInclusion p u)
      (h.isCompact_biUnion fun j _ ↦ isCompact_range
        (continuous_const.mul (padicIntUnitsInclusion p).continuous)) fun x hx ↦ ?_
    by_contra hx'
    exact hx (Set.mem_biUnion ((support_kirillovExtension f).subset hx')
      ⟨padicUnitPart p x, padicPrimeUnit_zpow_mul_padicIntUnitsInclusion_padicUnitPart x⟩)

/-- *The support condition of $`\operatorname{LP}(\mathbb{Q}_p^x, X)^{\Gamma}`.* A
$`\Gamma`-equivariant function lies in $`\operatorname{LP}(\mathbb{Q}_p^x, X)^{\Gamma}` exactly when
its values at $`p^j` vanish for $`j \ll 0`. -/
theorem mem_kirillovFunctions_iff_bddBelow {φ : ℚ_[p]ˣ → X} :
    φ ∈ σ.kirillovFunctions ↔
      (∀ (a : ℤ_[p]ˣ) (x : ℚ_[p]ˣ), φ (padicIntUnitsInclusion p a * x) = σ a (φ x)) ∧
        BddBelow (support fun j : ℤ ↦ φ (padicPrimeUnit p ^ j)) := by
  refine ⟨fun h ↦ ⟨(mem_kirillovFunctions_iff.1 h).1, ?_⟩, fun ⟨hφ, h⟩ ↦ ?_⟩
  · rw [← kirillovExtension_mem_kirillovFunctions_iff (σ := σ),
      kirillovExtension_eq (mem_kirillovFunctions_iff.1 h).1]
    exact h
  · rwa [← kirillovExtension_mem_kirillovFunctions_iff (σ := σ), kirillovExtension_eq hφ] at h

/-- *The support condition of $`\operatorname{LP}_c(\mathbb{Q}_p^x, X)^{\Gamma}`.* A
$`\Gamma`-equivariant function lies in $`\operatorname{LP}_c(\mathbb{Q}_p^x, X)^{\Gamma}` exactly
when only finitely many of its values at the powers of {lean}`p` are nonzero. -/
theorem mem_compactKirillovFunctions_iff_finite {φ : ℚ_[p]ˣ → X} :
    φ ∈ σ.compactKirillovFunctions ↔
      (∀ (a : ℤ_[p]ˣ) (x : ℚ_[p]ˣ), φ (padicIntUnitsInclusion p a * x) = σ a (φ x)) ∧
        (support fun j : ℤ ↦ φ (padicPrimeUnit p ^ j)).Finite := by
  refine ⟨fun h ↦ ⟨(mem_compactKirillovFunctions_iff.1 h).1, ?_⟩, fun ⟨hφ, h⟩ ↦ ?_⟩
  · rw [← kirillovExtension_mem_compactKirillovFunctions_iff (σ := σ),
      kirillovExtension_eq (mem_compactKirillovFunctions_iff.1 h).1]
    exact h
  · rwa [← kirillovExtension_mem_compactKirillovFunctions_iff (σ := σ),
      kirillovExtension_eq hφ] at h

variable (σ)

/-- $`\mathrm{LP}_c(\mathbb{Q}_p^x, X)^{\Gamma} \subseteq \mathrm{LP}(\mathbb{Q}_p^x, X)^{\Gamma}`.
-/
theorem compactKirillovFunctions_le_kirillovFunctions :
    σ.compactKirillovFunctions ≤ σ.kirillovFunctions := fun _ h ↦
  have h := mem_compactKirillovFunctions_iff_finite.1 h
  mem_kirillovFunctions_iff_bddBelow.2 ⟨h.1, h.2.bddBelow⟩

/-- *$`\mathrm{LP}_c(\mathbb{Q}_p^x, X)^{\Gamma} \subsetneq \mathrm{LP}(\mathbb{Q}_p^x, X)^{\Gamma}`
as soon as $`X \ne 0`.* For $`v \ne 0`, the equivariant extension of the family equal to $`v` at
every $`j \ge 0` and to $`0` at every $`j < 0` has support with closure
$`\mathbb{Z}_p \setminus \{0\} \cup \{0\}`, compact in $`\mathbb{Q}_p` but not in $`\mathbb{Q}_p^x`.
-/
theorem compactKirillovFunctions_lt_kirillovFunctions [Nontrivial X] :
    σ.compactKirillovFunctions < σ.kirillovFunctions := by
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  have hsupp : support (fun j : ℤ ↦ if 0 ≤ j then v else 0) = Set.Ici 0 := by
    ext j
    simp [hv]
  refine lt_of_le_of_ne (compactKirillovFunctions_le_kirillovFunctions σ) fun h ↦ ?_
  have hmem := (kirillovExtension_mem_kirillovFunctions_iff (σ := σ) _).2 (hsupp ▸ bddBelow_Ici)
  rw [← h, kirillovExtension_mem_compactKirillovFunctions_iff, hsupp] at hmem
  exact Set.Ici_infinite 0 hmem

/-- *$`\operatorname{LP}_c(\mathbb{Q}_p^x, X)^{\Gamma} \simeq_L \bigoplus_{j \in \mathbb{Z}} X`.*
Evaluation at the powers $`p^j` identifies the compactly supported Kirillov functions with the
finitely supported families indexed by $`\mathbb{Z}`; the inverse is the equivariant extension
({forward}`Representation.coe_compactKirillovFunctionsEquiv_symm_apply`). -/
def compactKirillovFunctionsEquiv : σ.compactKirillovFunctions ≃ₗ[L] (ℤ →₀ X) where
  toFun φ := Finsupp.ofSupportFinite (fun j ↦ (φ : ℚ_[p]ˣ → X) (padicPrimeUnit p ^ j))
    (mem_compactKirillovFunctions_iff_finite.1 φ.property).2
  map_add' φ ψ := by
    ext j
    simp [Finsupp.ofSupportFinite_coe]
  map_smul' c φ := by
    ext j
    simp [Finsupp.ofSupportFinite_coe]
  invFun f := ⟨σ.kirillovExtension f,
    (kirillovExtension_mem_compactKirillovFunctions_iff f).2
      (Finsupp.fun_support_eq f ▸ f.support.finite_toSet)⟩
  left_inv φ := Subtype.ext <| by
    simpa [Finsupp.ofSupportFinite_coe] using
      kirillovExtension_eq (mem_compactKirillovFunctions_iff.1 φ.property).1
  right_inv f := by
    ext j
    simp [Finsupp.ofSupportFinite_coe]

/-- The coordinates of $`\varphi \in \operatorname{LP}_c(\mathbb{Q}_p^x, X)^{\Gamma}` are its values
at the powers of {lean}`p`. -/
@[simp]
theorem compactKirillovFunctionsEquiv_apply (φ : σ.compactKirillovFunctions) (j : ℤ) :
    σ.compactKirillovFunctionsEquiv φ j = (φ : ℚ_[p]ˣ → X) (padicPrimeUnit p ^ j) :=
  (rfl)

/-- The function with coordinates {lean}`f` is the equivariant extension of {lean}`f`. -/
@[simp]
theorem coe_compactKirillovFunctionsEquiv_symm_apply (f : ℤ →₀ X) :
    ((σ.compactKirillovFunctionsEquiv.symm f : σ.compactKirillovFunctions) : ℚ_[p]ˣ → X) =
      σ.kirillovExtension f :=
  (rfl)

end Functions

/-! # The action of the mirabolic group -/

section Action

/-- *The Kirillov action of the affine group.* For a commutative ring {lean}`F` and an action
{lean}`τ` of the additive group of {lean}`F` on {lean}`X`, the matrix
$`\begin{pmatrix} a & b \\ 0 & 1 \end{pmatrix}` sends $`\varphi : F^x \to X` to
$`x \mapsto \tau(b x)(\varphi(a x))`. For $`F = \mathbb{Q}_p` this is the action of
$`P(\mathbb{Q}_p)`. -/
def kirillovAction {F : Type*} [CommRing F] (τ : Representation L (Multiplicative F) X) :
    Representation L (AffineGroup F) (Fˣ → X) where
  toFun g :=
    { toFun φ x := τ (ofAdd (g.left.toAdd * x)) (φ (g.right * x))
      map_add' φ ψ := funext fun x ↦ map_add _ _ _
      map_smul' c φ := funext fun x ↦ map_smul _ _ _ }
  map_one' := by
    ext φ x
    simp
  map_mul' g h := by
    ext φ x
    simp only [LinearMap.coe_mk, AddHom.coe_mk, _root_.mul_apply_eq_comp, mul_left, mul_right,
      toAdd_mul, affineAction_apply_toAdd, Units.val_mul]
    rw [← _root_.mul_apply_eq_comp (τ _), ← map_mul, ← ofAdd_add]
    congr 2
    · congr 1
      ring
    · rw [mul_left_comm, mul_assoc]

@[simp]
theorem kirillovAction_apply_apply {F : Type*} [CommRing F]
    (τ : Representation L (Multiplicative F) X) (g : AffineGroup F) (φ : Fˣ → X) (x : Fˣ) :
    kirillovAction τ g φ x = τ (ofAdd (g.left.toAdd * x)) (φ (g.right * x)) :=
  (rfl)

/-- $`u(b) = \begin{pmatrix} 1 & b \\ 0 & 1 \end{pmatrix}` acts on the value at {lean}`x` by
$`\tau(b x)`. -/
theorem kirillovAction_inl_apply {F : Type*} [CommRing F]
    (τ : Representation L (Multiplicative F) X) (b : F) (φ : Fˣ → X) (x : Fˣ) :
    kirillovAction τ (inl (ofAdd b)) φ x = τ (ofAdd (b * x)) (φ x) := by
  rw [kirillovAction_apply_apply, left_inl, right_inl, toAdd_ofAdd, one_mul]

/-- *Polynomials in the unipotent elements act pointwise.* Under the Kirillov action,
$`\left(\sum_i u(b_i)\right)^k` acts on the value at {lean}`x` by
$`\left(\sum_i \tau(b_i x)\right)^k`. -/
theorem sum_kirillovAction_inl_pow_apply {F ι : Type*} [CommRing F]
    (τ : Representation L (Multiplicative F) X) (s : Finset ι) (b : ι → F) (k : ℕ)
    (φ : Fˣ → X) (x : Fˣ) :
    ((∑ i ∈ s, kirillovAction τ (inl (ofAdd (b i)))) ^ k) φ x =
      ((∑ i ∈ s, τ (ofAdd (b i * x))) ^ k) (φ x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [pow_succ', mul_apply_eq_comp, LinearMap.sum_apply, Finset.sum_apply,
      kirillovAction_inl_apply, ih]

/-- $`\operatorname{diag}(p^m, 1)` acts on functions on $`\mathbb{Q}_p^x` by
$`\varphi \mapsto (x \mapsto \varphi(p^m x))`.
-/
theorem kirillovAction_padicPhi_zpow_apply (τ : Representation L (Multiplicative ℚ_[p]) X)
    (m : ℤ) (φ : ℚ_[p]ˣ → X) (x : ℚ_[p]ˣ) :
    kirillovAction τ (AffineGroup.padicPhi p ^ m) φ x = φ (padicPrimeUnit p ^ m * x) := by
  have h : (AffineGroup.padicPhi p ^ m).right = padicPrimeUnit p ^ m :=
    Units.ext (by simp [coe_padicPrimeUnit])
  simp [h]

variable (σ : Representation L ℤ_[p]ˣ X) {τ : Representation L (Multiplicative ℚ_[p]) X}
  (h : ∀ (a : ℤ_[p]ˣ) (y : ℚ_[p]) (v : X),
    σ a (τ (ofAdd y) v) = τ (ofAdd (((a : ℤ_[p]) : ℚ_[p]) * y)) (σ a v))

include h in
/-- The Kirillov action preserves $`\Gamma`-equivariance when
$`\sigma_a \tau(y) = \tau(a y) \sigma_a`. -/
private theorem kirillovAction_apply_padicIntUnitsInclusion_mul (g : AffineGroup ℚ_[p])
    {φ : ℚ_[p]ˣ → X}
    (hφ : ∀ (a : ℤ_[p]ˣ) (x : ℚ_[p]ˣ), φ (padicIntUnitsInclusion p a * x) = σ a (φ x))
    (a : ℤ_[p]ˣ) (x : ℚ_[p]ˣ) :
    kirillovAction τ g φ (padicIntUnitsInclusion p a * x) = σ a (kirillovAction τ g φ x) := by
  rw [kirillovAction_apply_apply, kirillovAction_apply_apply, h, ← hφ, Units.val_mul,
    coe_padicIntUnitsInclusion_apply, mul_left_comm g.left.toAdd, mul_left_comm g.right]

/-- The support of the translate $`g \varphi` lies in {lean}`g.right⁻¹` times the support of
{lean}`φ`. -/
private theorem support_kirillovAction_apply_subset (g : AffineGroup ℚ_[p]) (φ : ℚ_[p]ˣ → X) :
    support (kirillovAction τ g φ) ⊆ support (φ ∘ (g.right * ·)) := fun x hx ↦ by
  simp only [mem_support, comp_apply] at hx ⊢
  exact fun h0 ↦ hx (by simp [h0])

include h in
/-- *$`\operatorname{LP}(\mathbb{Q}_p^x, X)^{\Gamma}` is $`P`-stable.* -/
theorem kirillovAction_apply_mem_kirillovFunctions (g : AffineGroup ℚ_[p]) {φ : ℚ_[p]ˣ → X}
    (hφ : φ ∈ σ.kirillovFunctions) : kirillovAction τ g φ ∈ σ.kirillovFunctions := by
  rw [mem_kirillovFunctions_iff] at hφ ⊢
  refine ⟨kirillovAction_apply_padicIntUnitsInclusion_mul σ h g hφ.1, ?_⟩
  refine (hφ.2.image (continuous_const.mul continuous_id
    (f := fun _ : ℚ_[p] ↦ ((g.right⁻¹ : ℚ_[p]ˣ) : ℚ_[p])))).closure_of_subset ?_
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨_, subset_closure ⟨_, support_kirillovAction_apply_subset g φ hx, rfl⟩, ?_⟩
  simp

include h in
/-- *$`\operatorname{LP}_c(\mathbb{Q}_p^x, X)^{\Gamma}` is $`P`-stable.* -/
theorem kirillovAction_apply_mem_compactKirillovFunctions (g : AffineGroup ℚ_[p])
    {φ : ℚ_[p]ˣ → X} (hφ : φ ∈ σ.compactKirillovFunctions) :
    kirillovAction τ g φ ∈ σ.compactKirillovFunctions := by
  rw [mem_compactKirillovFunctions_iff] at hφ ⊢
  exact ⟨kirillovAction_apply_padicIntUnitsInclusion_mul σ h g hφ.1,
    (hφ.2.comp_homeomorph (Homeomorph.mulLeft g.right)).mono
      (support_kirillovAction_apply_subset g φ)⟩

/-- *$`\operatorname{LP}(\mathbb{Q}_p^x, X)^{\Gamma}` as a representation of $`P(\mathbb{Q}_p)`*,
for an action {lean}`τ` of $`\mathbb{Q}_p` with $`\sigma_a \tau(y) = \tau(a y) \sigma_a`. -/
def kirillovSubrep : Subrepresentation (kirillovAction τ) where
  toSubmodule := σ.kirillovFunctions
  apply_mem_toSubmodule g _ hφ := kirillovAction_apply_mem_kirillovFunctions σ h g hφ

/-- *$`\operatorname{LP}_c(\mathbb{Q}_p^x, X)^{\Gamma}` as a representation of $`P(\mathbb{Q}_p)`*,
for an action {lean}`τ` of $`\mathbb{Q}_p` with $`\sigma_a \tau(y) = \tau(a y) \sigma_a`. -/
def compactKirillovSubrep : Subrepresentation (kirillovAction τ) where
  toSubmodule := σ.compactKirillovFunctions
  apply_mem_toSubmodule g _ hφ := kirillovAction_apply_mem_compactKirillovFunctions σ h g hφ

@[simp]
theorem toSubmodule_kirillovSubrep : (σ.kirillovSubrep h).toSubmodule = σ.kirillovFunctions :=
  (rfl)

@[simp]
theorem toSubmodule_compactKirillovSubrep :
    (σ.compactKirillovSubrep h).toSubmodule = σ.compactKirillovFunctions :=
  (rfl)

/-- *$`\mathrm{LP}_c(\mathbb{Q}_p^x, X)^{\Gamma} \subseteq \mathrm{LP}(\mathbb{Q}_p^x, X)^{\Gamma}`
is an inclusion of $`P`-representations.* -/
theorem compactKirillovSubrep_le_kirillovSubrep :
    σ.compactKirillovSubrep h ≤ σ.kirillovSubrep h := by
  rw [← Subrepresentation.toSubmodule_le_toSubmodule, toSubmodule_compactKirillovSubrep,
    toSubmodule_kirillovSubrep]
  exact compactKirillovFunctions_le_kirillovFunctions σ

/-! # Functoriality in the coefficients -/

variable {X' : Type*} [AddCommMonoid X'] [Module L X']
  {τ' : Representation L (Multiplicative ℚ_[p]) X'}

variable {σ' : Representation L ℤ_[p]ˣ X'} {f : X →ₗ[L] X'}
  (hfσ : ∀ (a : ℤ_[p]ˣ) (v : X), f (σ a v) = σ' a (f v))

include hfσ in
/-- A $`\Gamma`-equivariant map of coefficients maps
$`\operatorname{LP}(\mathbb{Q}_p^x, X)^{\Gamma}` into
$`\operatorname{LP}(\mathbb{Q}_p^x, X')^{\Gamma}`. -/
theorem comp_mem_kirillovFunctions {φ : ℚ_[p]ˣ → X} (hφ : φ ∈ σ.kirillovFunctions) :
    f ∘ φ ∈ σ'.kirillovFunctions := by
  rw [mem_kirillovFunctions_iff] at hφ ⊢
  exact ⟨fun a x ↦ by simp [hφ.1 a x, hfσ], hφ.2.closure_of_subset <|
    (Set.image_mono (support_comp_subset (map_zero f) φ)).trans subset_closure⟩

include hfσ in
/-- A $`\Gamma`-equivariant map of coefficients maps
$`\operatorname{LP}_c(\mathbb{Q}_p^x, X)^{\Gamma}` into
$`\operatorname{LP}_c(\mathbb{Q}_p^x, X')^{\Gamma}`. -/
theorem comp_mem_compactKirillovFunctions {φ : ℚ_[p]ˣ → X}
    (hφ : φ ∈ σ.compactKirillovFunctions) : f ∘ φ ∈ σ'.compactKirillovFunctions := by
  rw [mem_compactKirillovFunctions_iff] at hφ ⊢
  exact ⟨fun a x ↦ by simp [hφ.1 a x, hfσ], hφ.2.comp_left (map_zero f)⟩

variable (h' : ∀ (a : ℤ_[p]ˣ) (y : ℚ_[p]) (v : X'),
    σ' a (τ' (ofAdd y) v) = τ' (ofAdd (((a : ℤ_[p]) : ℚ_[p]) * y)) (σ' a v))
  (hfτ : ∀ (y : ℚ_[p]) (v : X), f (τ (ofAdd y) v) = τ' (ofAdd y) (f v))

/-- *The $`P`-equivariant map
$`\operatorname{LP}(\mathbb{Q}_p^x, X)^{\Gamma} \to \operatorname{LP}(\mathbb{Q}_p^x, X')^{\Gamma}`*
induced by a map of coefficients commuting with the actions of $`\Gamma` and of $`\mathbb{Q}_p`. -/
def kirillovMap :
    IntertwiningMap (σ.kirillovSubrep h).toRepresentation
      (σ'.kirillovSubrep h').toRepresentation where
  toFun φ := ⟨f ∘ φ, comp_mem_kirillovFunctions σ hfσ φ.property⟩
  map_add' φ ψ := Subtype.ext <| funext fun x ↦ map_add f _ _
  map_smul' c φ := Subtype.ext <| funext fun x ↦ map_smul f c _
  isIntertwining' g := by
    ext φ x
    simp [hfτ]

@[simp]
theorem coe_kirillovMap_apply (φ : (σ.kirillovSubrep h).toSubmodule) :
    ((kirillovMap σ h hfσ h' hfτ φ : (σ'.kirillovSubrep h').toSubmodule) : ℚ_[p]ˣ → X') =
      f ∘ (φ : ℚ_[p]ˣ → X) :=
  (rfl)

/-- *The $`P`-equivariant map
$`\mathrm{LP}_c(\mathbb{Q}_p^x, X)^{\Gamma} \to \mathrm{LP}_c(\mathbb{Q}_p^x, X')^{\Gamma}`*
induced by a map of coefficients commuting with the actions of $`\Gamma` and of $`\mathbb{Q}_p`. -/
def compactKirillovMap :
    IntertwiningMap (σ.compactKirillovSubrep h).toRepresentation
      (σ'.compactKirillovSubrep h').toRepresentation where
  toFun φ := ⟨f ∘ φ, comp_mem_compactKirillovFunctions σ hfσ φ.property⟩
  map_add' φ ψ := Subtype.ext <| funext fun x ↦ map_add f _ _
  map_smul' c φ := Subtype.ext <| funext fun x ↦ map_smul f c _
  isIntertwining' g := by
    ext φ x
    simp [hfτ]

@[simp]
theorem coe_compactKirillovMap_apply (φ : (σ.compactKirillovSubrep h).toSubmodule) :
    ((compactKirillovMap σ h hfσ h' hfτ φ : (σ'.compactKirillovSubrep h').toSubmodule) :
      ℚ_[p]ˣ → X') = f ∘ (φ : ℚ_[p]ˣ → X) :=
  (rfl)

end Action

end Representation

/-! # The coefficient action $`\varepsilon(y) e^{t y}` -/

namespace AddChar

open Algebra (exists_pow_lsmul_smul_apply_eq_zero lsmul_smul_pow_apply_eq_zero)

variable {F K X : Type*} [CommSemiring F] [CommSemiring K] [Algebra F K] [AddCommGroup X]
  [Module K X] [Module ℚ X] {t : K} (ht : ∀ v : X, ∃ n, t ^ n • v = 0)

variable (ε : AddChar F K) (t) in
/-- *The coefficient action $`y \mapsto \varepsilon(y) e^{t y}`.* For an additive character
{lean}`ε` of {lean}`F` with values in an {lean}`F`-algebra {lean}`K` and an element $`t \in K`
acting locally nilpotently on the {lean}`K`-module {lean}`X`, the element $`y \in F` acts by
$`\varepsilon(y) e^{t y}`, where the exponential series is a finite sum at each vector
({forward}`AddChar.kirillovTwist_apply_eq_sum`). The Kirillov model uses $`F = \mathbb{Q}_p`. -/
def kirillovTwist : Representation K (Multiplicative F) X where
  toFun y := ε y.toAdd • (Module.End.locallyNilpotentExp _
    (exists_pow_lsmul_smul_apply_eq_zero ht y.toAdd)).toLinearMap
  map_one' := by
    ext v
    simp
  map_mul' y z := by
    ext v
    simp only [toAdd_mul, AddChar.map_add_eq_mul, LinearMap.smul_apply,
      _root_.mul_apply_eq_comp, LinearEquiv.coe_toLinearMap, map_smul, mul_smul,
      Module.End.locallyNilpotentExp_lsmul_add_smul ht]
    exact smul_comm _ _ _

variable (ε : AddChar F K)

/-- The action of {lean}`y` is $`\varepsilon(y)` times the exponential of {lean}`y • t`. -/
theorem kirillovTwist_apply (y : F) (v : X) :
    ε.kirillovTwist t ht (ofAdd y) v =
      ε y • Module.End.locallyNilpotentExp _ (exists_pow_lsmul_smul_apply_eq_zero ht y) v :=
  (rfl)

/-- *$`\varepsilon(y) e^{t y}` as a truncated series.* At a vector {lean}`v` killed by $`t^k`,
$`\varepsilon(y) e^{t y} v = \varepsilon(y) \sum_{i < k} (y t)^i v / i!`. -/
theorem kirillovTwist_apply_eq_sum {v : X} {k : ℕ} (hk : t ^ k • v = 0) (y : F) :
    ε.kirillovTwist t ht (ofAdd y) v =
      ε y • ∑ i ∈ Finset.range k, (i.factorial : ℚ)⁻¹ • ((y • t) ^ i • v) := by
  rw [kirillovTwist_apply, Module.End.locallyNilpotentExp_apply_eq_sum _ _
    (lsmul_smul_pow_apply_eq_zero hk y)]
  simp only [← map_pow, Algebra.lsmul_coe]

/-- *Naturality.* A {lean}`K`-linear map intertwines the actions $`\varepsilon(y) e^{t y}` on its
source and target. -/
theorem map_kirillovTwist_apply {X' : Type*} [AddCommGroup X'] [Module K X'] [Module ℚ X']
    (ht' : ∀ v : X', ∃ n, t ^ n • v = 0) (f : X →ₗ[K] X') (y : F) (v : X) :
    f (ε.kirillovTwist t ht (ofAdd y) v) = ε.kirillovTwist t ht' (ofAdd y) (f v) := by
  rw [kirillovTwist_apply, kirillovTwist_apply, map_smul,
    Module.End.map_locallyNilpotentExp _ _ (exists_pow_lsmul_smul_apply_eq_zero ht' y) f
      (fun w ↦ by simp only [Algebra.lsmul_coe, map_smul]) v]

/-- *Compatibility with $`\Gamma`.* Let {lean}`σ` act on {lean}`X` so that
$`\sigma_a(y t v) = (a y) t \sigma_a v` and
$`\sigma_a (\varepsilon(y) v) = \varepsilon(a y) \sigma_a v`, as for a semilinear action of
$`\mathbb{Z}_p^x` through the cyclotomic character. Then
$`\sigma_a \varepsilon(y) e^{t y} = \varepsilon(a y) e^{t a y} \sigma_a`, the compatibility under
which the Kirillov action preserves $`\operatorname{LP}(\mathbb{Q}_p^x, X)^{\Gamma}` and
$`\operatorname{LP}_c(\mathbb{Q}_p^x, X)^{\Gamma}`. -/
theorem apply_kirillovTwist_apply {p : ℕ} [Fact p.Prime] [Algebra ℚ_[p] K]
    (ε : AddChar ℚ_[p] K) {L : Type*} [CommSemiring L] [Module L X]
    (σ : Representation L ℤ_[p]ˣ X)
    (hσt : ∀ (a : ℤ_[p]ˣ) (y : ℚ_[p]) (v : X),
      σ a ((y • t) • v) = ((((a : ℤ_[p]) : ℚ_[p]) * y) • t) • σ a v)
    (hσε : ∀ (a : ℤ_[p]ˣ) (y : ℚ_[p]) (v : X),
      σ a (ε y • v) = ε (((a : ℤ_[p]) : ℚ_[p]) * y) • σ a v)
    (a : ℤ_[p]ˣ) (y : ℚ_[p]) (v : X) :
    σ a (ε.kirillovTwist t ht (ofAdd y) v) =
      ε.kirillovTwist t ht (ofAdd (((a : ℤ_[p]) : ℚ_[p]) * y)) (σ a v) := by
  rw [kirillovTwist_apply, kirillovTwist_apply, hσε,
    Module.End.map_locallyNilpotentExp _ _ (exists_pow_lsmul_smul_apply_eq_zero ht _) (σ a)
      (fun w ↦ by simpa only [Algebra.lsmul_coe] using hσt a y w) v]

/-! # Fixed vectors of $`\varepsilon(y) e^{t y}` -/

/-- *On vectors killed by {lean}`t`, $`\varepsilon(y) e^{t y}` is the scalar $`\varepsilon(y)`.* -/
theorem kirillovTwist_apply_of_smul_eq_zero {v : X} (hv : t • v = 0) (y : F) :
    ε.kirillovTwist t ht (ofAdd y) v = ε y • v := by
  rw [kirillovTwist_apply_eq_sum ht ε (k := 1) (by rwa [pow_one]) y]
  simp

/-- *{lean}`t` preserves the vectors fixed by $`\varepsilon(y) e^{t y}`.* If
$`\varepsilon(y) e^{t y}` fixes {lean}`v`, it also fixes {lean}`t • v`. -/
theorem kirillovTwist_apply_smul_eq_self {y : F} {v : X}
    (hv : ε.kirillovTwist t ht (ofAdd y) v = v) :
    ε.kirillovTwist t ht (ofAdd y) (t • v) = t • v := by
  rw [map_smul, hv]

/-- *If $`\varepsilon(y) = 1` and {lean}`y` is a unit, $`\varepsilon(y) e^{t y}` fixes exactly the
vectors killed by {lean}`t`.* -/
theorem kirillovTwist_apply_eq_self_iff_smul_eq_zero {y : F} (hy : IsUnit y) (hεy : ε y = 1)
    {v : X} : ε.kirillovTwist t ht (ofAdd y) v = v ↔ t • v = 0 := by
  refine ⟨fun hv ↦ ?_, fun hv ↦ by rw [kirillovTwist_apply_of_smul_eq_zero ht ε hv, hεy, one_smul]⟩
  obtain ⟨k, hk⟩ := ht v
  induction k generalizing v with
  | zero =>
    rw [pow_zero, one_smul] at hk
    rw [hk, smul_zero]
  | succ k ih =>
    -- `t v` is again fixed and is killed by `t ^ k`, so `t² v = 0` by induction, and then
    -- `ε(y) e^{t y}` acts on `v` by `v ↦ v + y t v`.
    have ht2 : t ^ 2 • v = 0 := by
      rw [pow_two, mul_smul]
      exact ih (kirillovTwist_apply_smul_eq_self ht ε hv) (by rwa [smul_smul, ← pow_succ])
    rw [kirillovTwist_apply_eq_sum ht ε ht2, hεy, one_smul, Finset.sum_range_succ,
      Finset.sum_range_one] at hv
    have hyt : algebraMap F K y • t • v = 0 := by
      simpa [Algebra.smul_def, mul_smul] using hv
    exact ((hy.map (algebraMap F K)).smul_left_cancel).1 (hyt.trans (smul_zero _).symm)

/-! # Sums of coefficient actions -/

section Sum

variable {ι : Type*} (s : Finset ι) (y : ι → F)

/-- *On vectors killed by {lean}`t`, $`\sum_i \varepsilon(y_i) e^{t y_i}` is the scalar
$`\sum_i \varepsilon(y_i)`.* -/
theorem sum_kirillovTwist_apply_of_smul_eq_zero {v : X} (hv : t • v = 0) :
    (∑ i ∈ s, ε.kirillovTwist t ht (ofAdd (y i))) v = (∑ i ∈ s, ε (y i)) • v := by
  simp [LinearMap.sum_apply, kirillovTwist_apply_of_smul_eq_zero ht ε hv, Finset.sum_smul]

variable {s y}

/-- *$`\sum_i \varepsilon(y_i) e^{t y_i}` is injective when $`\sum_i \varepsilon(y_i)` is a unit.*
-/
theorem eq_zero_of_sum_kirillovTwist_apply_eq_zero (hs : IsUnit (∑ i ∈ s, ε (y i))) {v : X}
    (hv : (∑ i ∈ s, ε.kirillovTwist t ht (ofAdd (y i))) v = 0) : v = 0 :=
  Module.End.eq_zero_of_apply_eq_zero_of_forall_smul_eq_zero ht _ hs
    (fun _ hw ↦ sum_kirillovTwist_apply_of_smul_eq_zero ht ε s y hw) hv

/-- *Every power of $`\sum_i \varepsilon(y_i) e^{t y_i}` is injective when
$`\sum_i \varepsilon(y_i)` is a unit.* -/
theorem eq_zero_of_sum_kirillovTwist_pow_apply_eq_zero (hs : IsUnit (∑ i ∈ s, ε (y i))) {k : ℕ}
    {v : X} (hv : ((∑ i ∈ s, ε.kirillovTwist t ht (ofAdd (y i))) ^ k) v = 0) : v = 0 := by
  induction k generalizing v with
  | zero => simpa using hv
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp] at hv
    exact ih (eq_zero_of_sum_kirillovTwist_apply_eq_zero ht ε hs hv)

/-- *$`\left(\sum_i \varepsilon(y_i) e^{t y_i}\right)^k` kills the vectors killed by $`t^k` when
$`\sum_i \varepsilon(y_i) = 0`.* -/
theorem sum_kirillovTwist_pow_apply_eq_zero (hs : ∑ i ∈ s, ε (y i) = 0) {k : ℕ} {v : X}
    (hv : t ^ k • v = 0) : ((∑ i ∈ s, ε.kirillovTwist t ht (ofAdd (y i))) ^ k) v = 0 := by
  induction k generalizing v with
  | zero => simpa using hv
  | succ k ih =>
    -- The operator kills `t^k v`, which is killed by `t`, so it sends `v` to a vector killed by
    -- `t^k`.
    rw [pow_succ, mul_apply_eq_comp]
    refine ih ?_
    rw [← map_smul, sum_kirillovTwist_apply_of_smul_eq_zero ht ε s y
      (by rwa [smul_smul, ← pow_succ']), hs, zero_smul]

end Sum

end AddChar

namespace AddChar

variable {F K X : Type*} [CommSemiring F] [CommRing K] [Algebra F K] [AddCommGroup X]
  [Module K X] [Module ℚ X] {t : K} (ht : ∀ v : X, ∃ n, t ^ n • v = 0) (ε : AddChar F K)

/-- *$`\varepsilon(y) e^{t y}` fixes no nonzero vector when $`\varepsilon(y) - 1` is a unit.* -/
theorem eq_zero_of_kirillovTwist_apply_eq_self {y : F} (hy : IsUnit (ε y - 1)) {v : X}
    (hv : ε.kirillovTwist t ht (ofAdd y) v = v) : v = 0 :=
  -- `ε(y) e^{t y} - 1` acts on the vectors killed by `t` by the unit `ε(y) - 1`.
  Module.End.eq_zero_of_apply_eq_zero_of_forall_smul_eq_zero ht
    (ε.kirillovTwist t ht (ofAdd y) - 1) hy
    (fun w hw ↦ by
      rw [LinearMap.sub_apply, kirillovTwist_apply_of_smul_eq_zero ht ε hw, one_apply_eq_self,
        sub_smul, one_smul])
    (by rw [LinearMap.sub_apply, hv, one_apply_eq_self, sub_self])

end AddChar

/-! # Functions fixed by unipotent elements -/

namespace Representation

section General

variable {L X : Type*} [CommSemiring L] [AddCommMonoid X] [Module L X]

/-- *No nonzero function is fixed by the whole unipotent subgroup.* If some $`\tau(y)` fixes no
nonzero vector of {lean}`X`, then the only function $`F^x \to X` fixed by every
$`u(b) = \begin{pmatrix} 1 & b \\ 0 & 1 \end{pmatrix}` under the Kirillov action is zero, since
$`u(y x^{-1})` acts on the value at $`x` by $`\tau(y)`. For the coefficient action
$`\varepsilon(y) e^{t y}` the hypothesis holds as soon as $`\varepsilon(y) - 1` is a unit
({name}`AddChar.eq_zero_of_kirillovTwist_apply_eq_self`). -/
theorem eq_zero_of_forall_kirillovAction_inl_eq_self {F : Type*} [CommRing F]
    {τ : Representation L (Multiplicative F) X} {y : F} (hτ : ∀ v, τ (ofAdd y) v = v → v = 0)
    {φ : Fˣ → X} (hφ : ∀ b : F, kirillovAction τ (inl (ofAdd b)) φ = φ) : φ = 0 := funext fun x ↦
  hτ _ <| by
    simpa only [kirillovAction_inl_apply, Units.inv_mul_cancel_right] using
      congr_fun (hφ (y * ↑x⁻¹)) x

end General

section Padic

variable {p : ℕ} [Fact p.Prime] {K X : Type*} [CommSemiring K] [Algebra ℚ_[p] K]
  [AddCommGroup X] [Module K X] [Module ℚ X] {t : K} (ht : ∀ v : X, ∃ n, t ^ n • v = 0)
  (ε : AddChar ℚ_[p] K)

/-- If {lean}`ε` is trivial on $`\mathbb{Z}_p`, a function $`\mathbb{Q}_p^x \to X` fixed by
$`u(p^N \mathbb{Z}_p)` under the Kirillov action of $`\varepsilon(y) e^{t y}` takes values killed by
{lean}`t`. -/
theorem smul_apply_eq_zero_of_forall_kirillovAction_inl_eq_self
    (hε : ∀ c : ℤ_[p], ε c = 1) {N : ℤ} {φ : ℚ_[p]ˣ → X}
    (hφ : ∀ c : ℤ_[p], kirillovAction (ε.kirillovTwist t ht)
      (inl (ofAdd ((p : ℚ_[p]) ^ N * c))) φ = φ) (x : ℚ_[p]ˣ) : t • φ x = 0 := by
  have hp : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  -- For large `m`, `u(p^(N+m))` acts on the value at `x` by `e^{t y}` with
  -- `y = p^(N+m) x ∈ ℤ_p` nonzero.
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt ‖(p : ℚ_[p]) ^ N * x‖ hp
  have hy : ‖(p : ℚ_[p]) ^ N * (p : ℚ_[p]) ^ m * x‖ ≤ 1 := by
    rw [mul_right_comm, mul_comm, ← zpow_natCast]
    exact Padic.norm_p_zpow_mul_le_one_iff.2 (by simpa using hm.le)
  have hy0 : (p : ℚ_[p]) ^ N * (p : ℚ_[p]) ^ m * x ≠ 0 := by simp [hp0, zpow_ne_zero]
  refine (ε.kirillovTwist_apply_eq_self_iff_smul_eq_zero ht (Ne.isUnit hy0)
    (hε ⟨_, hy⟩)).1 ?_
  simpa only [kirillovAction_inl_apply, PadicInt.coe_pow, PadicInt.coe_natCast] using
    congr_fun (hφ ((p : ℤ_[p]) ^ m)) x

/-- If {lean}`ε` is trivial on $`\mathbb{Z}_p`, a function $`\mathbb{Q}_p^x \to X` whose values are
killed by {lean}`t` and vanish for $`\|x\| > p^N` is fixed by $`u(p^N \mathbb{Z}_p)` under the
Kirillov action of $`\varepsilon(y) e^{t y}`. -/
theorem kirillovAction_kirillovTwist_inl_zpow_mul_eq_self (hε : ∀ c : ℤ_[p], ε c = 1) {N : ℤ}
    {φ : ℚ_[p]ˣ → X} (htφ : ∀ x, t • φ x = 0)
    (hφ : ∀ x : ℚ_[p]ˣ, φ x ≠ 0 → ‖(x : ℚ_[p])‖ ≤ (p : ℝ) ^ N) (c : ℤ_[p]) :
    kirillovAction (ε.kirillovTwist t ht) (inl (ofAdd ((p : ℚ_[p]) ^ N * c))) φ = φ := by
  ext x
  rw [kirillovAction_inl_apply]
  by_cases hx : φ x = 0
  · rw [hx, map_zero]
  -- `u(p^N c)` multiplies the value at `x` by `ε(p^N c x)`, and `p^N c x ∈ ℤ_p`.
  have hy : ‖(p : ℚ_[p]) ^ N * c * x‖ ≤ 1 := by
    rw [mul_right_comm, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (Padic.norm_p_zpow_mul_le_one_iff.2 (hφ x hx))).trans c.norm_le_one
  rw [ε.kirillovTwist_apply_of_smul_eq_zero ht (htφ x), hε ⟨_, hy⟩, one_smul]

/-- *The $`u`-smooth functions with bounded support.* If {lean}`ε` is trivial on $`\mathbb{Z}_p`, a
function $`\mathbb{Q}_p^x \to X` with bounded support, such as one in
$`\operatorname{LP}(\mathbb{Q}_p^x, X)^{\Gamma}` (whose support has compact, hence bounded,
closure), is fixed by some open subgroup $`u(p^N \mathbb{Z}_p)` of the unipotent subgroup under the
Kirillov action of $`\varepsilon(y) e^{t y}` exactly when {lean}`t` kills all its values. -/
theorem exists_forall_kirillovAction_inl_eq_self_iff (hε : ∀ c : ℤ_[p], ε c = 1)
    {φ : ℚ_[p]ˣ → X} (hφ : Bornology.IsBounded (((↑) : ℚ_[p]ˣ → ℚ_[p]) '' support φ)) :
    (∃ N : ℤ, ∀ c : ℤ_[p], kirillovAction (ε.kirillovTwist t ht)
      (inl (ofAdd ((p : ℚ_[p]) ^ N * c))) φ = φ) ↔ ∀ x, t • φ x = 0 := by
  refine ⟨fun ⟨N, h⟩ ↦ smul_apply_eq_zero_of_forall_kirillovAction_inl_eq_self ht ε hε h,
    fun htφ ↦ ?_⟩
  -- The support of `φ` is bounded, so it lies in a ball of radius `p ^ n`.
  obtain ⟨R, hR⟩ := hφ.exists_norm_le
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt R (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)
  refine ⟨n, kirillovAction_kirillovTwist_inl_zpow_mul_eq_self ht ε hε htφ fun x hx ↦ ?_⟩
  rw [zpow_natCast]
  exact (hR _ ⟨x, hx, rfl⟩).trans hn.le

end Padic

section PadicRing

variable {p : ℕ} [Fact p.Prime] {K X : Type*} [CommRing K] [Algebra ℚ_[p] K]
  [AddCommGroup X] [Module K X] [Module ℚ X] {t : K} (ht : ∀ v : X, ∃ n, t ^ n • v = 0)
  (ε : AddChar ℚ_[p] K)

/-- If $`\varepsilon(p^{-1}) - 1` is a unit, a function $`\mathbb{Q}_p^x \to X` fixed by
$`u(p^N \mathbb{Z}_p)` under the Kirillov action of $`\varepsilon(y) e^{t y}` vanishes at every
{lean}`x` with $`\|x\| > p^N`. -/
theorem apply_eq_zero_of_forall_kirillovAction_inl_eq_self
    (hε : IsUnit (ε (p : ℚ_[p])⁻¹ - 1)) {N : ℤ} {φ : ℚ_[p]ˣ → X}
    (hφ : ∀ c : ℤ_[p], kirillovAction (ε.kirillovTwist t ht)
      (inl (ofAdd ((p : ℚ_[p]) ^ N * c))) φ = φ) {x : ℚ_[p]ˣ}
    (hx : (p : ℝ) ^ N < ‖(x : ℚ_[p])‖) : φ x = 0 := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  -- `c = (p^(N+1) x)⁻¹` lies in `ℤ_p`, and `u(p^N c)` acts on the value at `x` by
  -- `ε(p⁻¹) e^{t/p}`.
  set c : ℚ_[p] := ((p : ℚ_[p]) ^ (N + 1) * x)⁻¹
  -- `‖p^(N+1) x‖ > p⁻¹`, so `‖c‖ < p`, hence `‖c‖ ≤ 1` since norms are powers of `p`.
  have hpx : (p : ℝ)⁻¹ < ‖(p : ℚ_[p]) ^ (N + 1) * x‖ := by
    rw [norm_mul, Padic.norm_p_zpow]
    calc (p : ℝ)⁻¹ = (p : ℝ) ^ (-(N + 1)) * (p : ℝ) ^ N := by
          rw [← zpow_add₀ hp.ne', show -(N + 1) + N = -1 by ring, zpow_neg_one]
      _ < (p : ℝ) ^ (-(N + 1)) * ‖(x : ℚ_[p])‖ := by gcongr
  have hcp : ‖c‖ < p := by
    rw [norm_inv]
    exact inv_lt_of_inv_lt₀ hp hpx
  have hc : ‖c‖ ≤ 1 := by
    have h := (Padic.norm_le_pow_iff_norm_lt_pow_add_one c 0).2 (by rwa [zero_add, zpow_one])
    rwa [zpow_zero] at h
  refine ε.eq_zero_of_kirillovTwist_apply_eq_self ht (y := (p : ℚ_[p])⁻¹) hε ?_
  have h := congr_fun (hφ ⟨c, hc⟩) x
  rw [kirillovAction_inl_apply] at h
  have hyx : (p : ℚ_[p]) ^ N * c * x = (p : ℚ_[p])⁻¹ := by
    simp only [c]
    rw [zpow_add_one₀ hp0]
    field_simp
  rw [← hyx]
  exact h

/-- *The functions fixed by $`u(p^N \mathbb{Z}_p)`.* Let {lean}`ε` be trivial on $`\mathbb{Z}_p`
with $`\varepsilon(p^{-1}) - 1` a unit, as for the additive character attached to a compatible
system of {lean}`p`-power roots of unity. A function $`\mathbb{Q}_p^x \to X` is fixed by every
$`u(p^N c)`, $`c \in \mathbb{Z}_p`, under the Kirillov action of $`\varepsilon(y) e^{t y}` exactly
when its values are killed by {lean}`t` and vanish for $`\|x\| > p^N`. -/
theorem forall_kirillovAction_inl_eq_self_iff (hε : ∀ c : ℤ_[p], ε c = 1)
    (hεp : IsUnit (ε (p : ℚ_[p])⁻¹ - 1)) {N : ℤ} {φ : ℚ_[p]ˣ → X} :
    (∀ c : ℤ_[p], kirillovAction (ε.kirillovTwist t ht)
      (inl (ofAdd ((p : ℚ_[p]) ^ N * c))) φ = φ) ↔
      (∀ x, t • φ x = 0) ∧ ∀ x : ℚ_[p]ˣ, φ x ≠ 0 → ‖(x : ℚ_[p])‖ ≤ (p : ℝ) ^ N :=
  ⟨fun hφ ↦ ⟨smul_apply_eq_zero_of_forall_kirillovAction_inl_eq_self ht ε hε hφ,
    fun _ hx ↦ le_of_not_gt fun h ↦ hx
      (apply_eq_zero_of_forall_kirillovAction_inl_eq_self ht ε hεp hφ h)⟩,
    fun h ↦ kirillovAction_kirillovTwist_inl_zpow_mul_eq_self ht ε hε h.1 h.2⟩

end PadicRing

end Representation
