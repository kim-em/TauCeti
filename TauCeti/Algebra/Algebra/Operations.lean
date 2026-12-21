/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Tactic.Ring
import scripts.DocRoles

set_option doc.verso true

/-!
# Products and powers of submodules of an algebra

Facts about the powers of a submodule of an algebra, and how left multiplication by an element
interacts with products of submodules.

Once the powers of a submodule $`M` repeat once, $`M^{n + 1} = M^n`, they are constant from $`n` on.
This is {name (scope := "TauCeti.Algebra.Group.Pow")}`TauCeti.pow_eq_pow_of_pow_succ_eq_pow` for
submodules, which Mathlib makes a monoid only over a commutative base
({name}`Submodule.idemSemiring`). Only the recursion $`M^{k + 1} = M^k \cdot M` is used, so it holds
without that assumption, in particular for left ideals ($`\operatorname{Ideal}(R)`) of a
noncommutative ring.

To bound $`\operatorname{span}(R, s)^{t + 1}` by the span of a set $`W(t)` of words (for instance
the words left irreducible by a rewriting system), it suffices that
$`s \subseteq \operatorname{span}(R, W(0))` and that each product $`b \cdot c` of a word
$`b \in W t` with a generator $`c \in s` lies in $`\operatorname{span}(R, W(t + 1))`; the induction
on $`t` is {forward}`Submodule.span_pow_succ_le_span_of_forall_mul_mem`. Likewise, an algebra
homomorphism mapping $`M` into $`N` maps $`M^n` into $`N^n` ({forward}`Submodule.map_pow_le_pow`,
{forward}`AlgHom.apply_mem_pow_of_mem_pow`).

For submodules $`X` and $`Y` of a commutative algebra, write $`V = X \sqcup Y`. A product of
$`i + j + 1` elements of $`V` is a sum of products with at least $`i + 1` factors from $`X` or at
least $`j + 1` factors from $`Y`, so

  $`V^{i + j + 1} \le X^{i + 1} \cdot V^j \sqcup Y^{j + 1} \cdot V^i`.

For $`X = R \cdot x_0` and $`Y = R \cdot x_1` this says that a form of degree $`i + j + 1` in two
variables is $`x_0^{i + 1} \cdot a + x_1^{j + 1} \cdot b` with $`a` and $`b` forms of degrees $`j`
and $`i`, the input to the computation of the cohomology of the twisting sheaves on the projective
line. Mathlib's
{name (scope := "Mathlib.RingTheory.Ideal.Operations")}`Ideal.sup_pow_add_le_pow_sup_pow` is the
analogous bound for ideals, where the cofactors $`V^j` and $`V^i` are absorbed.

The image of a submodule $`P` under left multiplication by $`c` is the product
$`\operatorname{span}(R, \{c\}) \cdot P` ({forward}`Submodule.map_mulLeft_eq_span_singleton_mul`),
so in a commutative algebra left multiplication by $`c` commutes with products of submodules
({forward}`Submodule.mul_map_mulLeft`). The spans of a unit and of its inverse are mutually inverse
submodules.

When {name}`algebraMap` from $`R` to $`A` is injective, the submodule $`1 = R \cdot 1` of $`A` is a
copy of $`R` ({forward}`Submodule.oneEquivOfInjective`), with basis the single vector $`1`
({forward}`Submodule.basisOneOfInjective`); for instance $`\mathbb{Z}` inside $`\mathbb{Q}`, or
$`\mathbb{Z}_p` inside $`\mathbb{Q}_p`.

The span $`R \cdot \operatorname{algebraMap}(R, A, t)` consists of the images of the multiples of
$`t`; along an injective {name}`algebraMap`, membership of $`\operatorname{algebraMap}(R, A, x)` in
it is divisibility $`t \mid x`.

## Main results

* {forward}`Submodule.pow_eq_pow_of_pow_succ_eq_pow`: $`M^{n + 1} = M^n` propagates to all
  $`k \ge n`.
* {forward}`Submodule.span_pow_succ_le_span_of_forall_mul_mem`:
  $`\operatorname{span}(R, s)^{t + 1} \le \operatorname{span}(R, W(t))` if
  $`s \subseteq \operatorname{span}(R, W(0))` and right multiplication by $`s` maps each $`W(t)`
  into $`\operatorname{span}(R, W(t + 1))`.
* {forward}`Submodule.map_pow_le_pow` and {forward}`AlgHom.apply_mem_pow_of_mem_pow`: an algebra
  homomorphism mapping $`M` into $`N` maps $`M^n` into $`N^n`.
* {forward}`Submodule.sup_pow_add_add_one_le`: $`(X \sqcup Y)^{i + j + 1}` is contained in
  $`X^{i + 1} \cdot (X \sqcup Y)^j \sqcup Y^{j + 1} \cdot (X \sqcup Y)^i`.
* {forward}`Submodule.map_mulLeft_eq_span_singleton_mul`, {forward}`Submodule.mul_map_mulLeft`: left
  multiplication by $`c` maps $`P` to $`\operatorname{span}(R, \{c\}) \cdot P`, and commutes with
  products of submodules.
* {forward}`Submodule.oneEquivOfInjective`, {forward}`Submodule.basisOneOfInjective`: for injective
  {name}`algebraMap`, the submodule $`(1 : \operatorname{Submodule}(R, A))` is isomorphic to $`R`,
  with basis $`1`.
* {forward}`Submodule.span_singleton_mul_span_singleton_inv` and
  {forward}`Submodule.span_singleton_inv_mul_span_singleton`: the spans of a unit $`u` and of
  $`u^{-1}` multiply to $`1` in either order.
* {forward}`Submodule.algebraMap_mem_span_singleton_algebraMap_iff`: along an injective
  {name}`algebraMap`,
  $`\operatorname{algebraMap}(R, A, x) \in R \cdot \operatorname{algebraMap}(R, A, t) \iff t \mid x`.
-/

public section

namespace Submodule

section Semiring

variable {R A : Type*} [Semiring R] [Semiring A] [Module R A] [IsScalarTower R A A]

/-- Once the powers of a submodule repeat once, they are constant from that point on.

Over a commutative base this is
{name (scope := "TauCeti.Algebra.Group.Pow")}`TauCeti.pow_eq_pow_of_pow_succ_eq_pow`; here neither
{lean}`R` nor {lean}`A` need be commutative. -/
theorem pow_eq_pow_of_pow_succ_eq_pow {M : Submodule R A} {n : ℕ} (h : M ^ (n + 1) = M ^ n)
    {k : ℕ} (hk : n ≤ k) : M ^ k = M ^ n := by
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ m _ ih => rw [Submodule.pow_succ, ih, ← Submodule.pow_succ, h]

end Semiring

section Algebra

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]

/-- *Bounding powers of a span by words.* Let $`W(t)` be sets of words with
{lean}`s ⊆ span R (W 0)`, such that each product of a word in $`W(t)` with an element of {lean}`s`
is an {lean}`R`-linear combination of words in $`W(t + 1)`. Then every product of $`t + 1` elements
of {lean}`span R s` is an {lean}`R`-linear combination of words in $`W(t)`. -/
theorem span_pow_succ_le_span_of_forall_mul_mem {s : Set A} {W : ℕ → Set A}
    (h₀ : s ⊆ span R (W 0)) (hS : ∀ t, ∀ b ∈ W t, ∀ c ∈ s, b * c ∈ span R (W (t + 1)))
    (t : ℕ) : span R s ^ (t + 1) ≤ span R (W t) := by
  induction t with
  | zero => rwa [pow_one, span_le]
  | succ t ih =>
    rw [pow_succ]
    refine (mul_le_mul' ih le_rfl).trans ?_
    rw [span_mul_span, span_le]
    rintro _ ⟨b, hb, c, hc, rfl⟩
    exact hS t b hb c hc

/-- An algebra homomorphism mapping a submodule {lean}`M` into {lean}`N` maps $`M^n` into $`N^n`. -/
protected theorem map_pow_le_pow {B : Type*} [Semiring B] [Algebra R B]
    {M : Submodule R A} {N : Submodule R B} (f : A →ₐ[R] B) (hf : M.map f.toLinearMap ≤ N)
    (n : ℕ) : (M ^ n).map f.toLinearMap ≤ N ^ n := by
  rw [Submodule.map_pow]
  exact pow_le_pow_left hf n

/-- Elementwise form of {name}`Submodule.map_pow_le_pow`: if an algebra homomorphism maps {lean}`M`
into {lean}`N`, it maps every element of $`M^n` into $`N^n`. -/
theorem _root_.AlgHom.apply_mem_pow_of_mem_pow {B : Type*} [Semiring B] [Algebra R B]
    {M : Submodule R A} {N : Submodule R B} (f : A →ₐ[R] B) (hf : M.map f.toLinearMap ≤ N)
    {n : ℕ} {a : A} (ha : a ∈ M ^ n) : f a ∈ N ^ n := by
  simpa only [AlgHom.toLinearMap_apply] using Submodule.map_pow_le_pow f hf n (mem_map_of_mem ha)

/-- The image of a submodule {lean}`P` under left multiplication by {lean}`c` is
{lean}`span R {c} * P`. -/
theorem map_mulLeft_eq_span_singleton_mul (P : Submodule R A) (c : A) :
    P.map (LinearMap.mulLeft R c) = span R {c} * P := by
  ext z
  simp [mem_span_singleton_mul]

/-- For injective {lean}`algebraMap R A`, the submodule {lean}`(1 : Submodule R A)`, the image of
{lean}`R`, is isomorphic to {lean}`R`. -/
noncomputable def oneEquivOfInjective (h : Function.Injective (algebraMap R A)) :
    (1 : Submodule R A) ≃ₗ[R] R :=
  LinearEquiv.ofEq _ _ one_eq_range ≪≫ₗ (LinearEquiv.ofInjective (Algebra.linearMap R A) h).symm

/-- The inverse of {name}`Submodule.oneEquivOfInjective` is the algebra map. -/
@[simp]
theorem coe_oneEquivOfInjective_symm_apply (h : Function.Injective (algebraMap R A)) (r : R) :
    ((oneEquivOfInjective h).symm r : A) = algebraMap R A r :=
  (rfl)

/-- {name}`Submodule.oneEquivOfInjective` inverts the algebra map. -/
@[simp]
theorem algebraMap_oneEquivOfInjective (h : Function.Injective (algebraMap R A))
    (x : (1 : Submodule R A)) : algebraMap R A (oneEquivOfInjective h x) = x := by
  rw [← coe_oneEquivOfInjective_symm_apply h, LinearEquiv.symm_apply_apply]

/-- For injective {lean}`algebraMap R A`, the submodule {lean}`(1 : Submodule R A)` has the basis
$`1`, indexed by any type {lean}`ι` with exactly one element. -/
noncomputable def basisOneOfInjective (ι : Type*) [Unique ι]
    (h : Function.Injective (algebraMap R A)) : Module.Basis ι R (1 : Submodule R A) :=
  (Module.Basis.singleton ι R).map (oneEquivOfInjective h).symm

/-- The vector of {name}`Submodule.basisOneOfInjective` is $`1`. -/
@[simp]
theorem coe_basisOneOfInjective (ι : Type*) [Unique ι] (h : Function.Injective (algebraMap R A))
    (i : ι) : (basisOneOfInjective ι h i : A) = 1 := by
  simp [basisOneOfInjective]

/-- The spans of a unit and of its inverse multiply to $`1`. -/
@[simp]
theorem span_singleton_mul_span_singleton_inv (u : Aˣ) :
    span R {(u : A)} * span R {((u⁻¹ : Aˣ) : A)} = 1 := by
  rw [span_mul_span, Set.singleton_mul_singleton, Units.mul_inv, one_eq_span]

/-- The spans of the inverse of a unit and of the unit multiply to $`1`. -/
@[simp]
theorem span_singleton_inv_mul_span_singleton (u : Aˣ) :
    span R {((u⁻¹ : Aˣ) : A)} * span R {(u : A)} = 1 := by
  rw [span_mul_span, Set.singleton_mul_singleton, Units.inv_mul, one_eq_span]

/-- Along an injective {name}`algebraMap`, {lean}`algebraMap R A x ∈ R ∙ algebraMap R A t` is
divisibility $`t \mid x`. -/
theorem algebraMap_mem_span_singleton_algebraMap_iff
    (hinj : Function.Injective (algebraMap R A)) {t x : R} :
    algebraMap R A x ∈ R ∙ algebraMap R A t ↔ t ∣ x := by
  rw [mem_span_singleton]
  refine ⟨fun ⟨r, hr⟩ ↦ ⟨r, hinj ?_⟩, fun ⟨r, hr⟩ ↦ ⟨r, ?_⟩⟩
  · rw [← hr, Algebra.smul_def, ← map_mul, mul_comm]
  · rw [hr, Algebra.smul_def, ← map_mul, mul_comm]

end Algebra

section Ring

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- The multiples $`r \cdot \operatorname{algebraMap}(R, A, t)` lie in the image of
{lean}`algebraMap R A`. -/
theorem mem_range_of_mem_span_singleton_algebraMap {t : R} {x : A}
    (hx : x ∈ R ∙ algebraMap R A t) : x ∈ (algebraMap R A).range := by
  obtain ⟨r, rfl⟩ := mem_span_singleton.1 hx
  exact ⟨r * t, by simp [Algebra.smul_def]⟩

/-- $`\operatorname{algebraMap}(R, A, t)` times an element of the image of {lean}`algebraMap R A` is
a multiple of $`\operatorname{algebraMap}(R, A, t)`. -/
theorem algebraMap_mul_mem_span_singleton_algebraMap {t : R} {x : A}
    (hx : x ∈ (algebraMap R A).range) : algebraMap R A t * x ∈ R ∙ algebraMap R A t := by
  obtain ⟨r, rfl⟩ := hx
  exact mem_span_singleton.2 ⟨r, by rw [Algebra.smul_def, Algebra.commutes]⟩

end Ring

section CommSemiring

variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]

/-- The case $`i = 0` of {forward}`Submodule.sup_pow_add_add_one_le`. -/
private theorem sup_pow_succ_le_mul_sup_pow_mul_sup (X Y : Submodule R A) (j : ℕ) :
    (X ⊔ Y) ^ (j + 1) ≤ X * (X ⊔ Y) ^ j ⊔ Y ^ (j + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', sup_mul]
    refine sup_le le_sup_left ?_
    calc Y * (X ⊔ Y) ^ (j + 1) ≤ Y * (X * (X ⊔ Y) ^ j ⊔ Y ^ (j + 1)) := by gcongr
      _ = X * (Y * (X ⊔ Y) ^ j) ⊔ Y ^ (j + 1 + 1) := by
        simp only [← add_eq_sup]; ring
      _ ≤ X * (X ⊔ Y) ^ (j + 1) ⊔ Y ^ (j + 1 + 1) := by
        rw [pow_succ' _ j]; gcongr; exact le_sup_right

/-- *Powers of a sum of two submodules.* A product of $`i + j + 1` elements of $`X \sqcup Y` has at
least $`i + 1` factors from {lean}`X` or at least $`j + 1` factors from {lean}`Y`:
$`(X \sqcup Y)^{i + j + 1} \le X^{i + 1} \cdot (X \sqcup Y)^j \sqcup Y^{j + 1} \cdot (X \sqcup Y)^i`.
-/
theorem sup_pow_add_add_one_le (X Y : Submodule R A) (i j : ℕ) :
    (X ⊔ Y) ^ (i + j + 1) ≤ X ^ (i + 1) * (X ⊔ Y) ^ j ⊔ Y ^ (j + 1) * (X ⊔ Y) ^ i := by
  induction i generalizing j with
  | zero => simpa using sup_pow_succ_le_mul_sup_pow_mul_sup X Y j
  | succ i ih =>
    induction j with
    | zero =>
      simpa [sup_comm, add_comm] using sup_pow_succ_le_mul_sup_pow_mul_sup Y X (i + 1)
    | succ j ihj =>
      -- split off one factor of `X ⊔ Y`: its `X`-part uses the bound for `(i, j + 1)`, its
      -- `Y`-part the bound for `(i + 1, j)`
      rw [show i + 1 + (j + 1) + 1 = (i + (j + 1) + 1) + 1 by omega, pow_succ', sup_mul]
      apply sup_le
      · calc X * (X ⊔ Y) ^ (i + (j + 1) + 1)
            ≤ X * (X ^ (i + 1) * (X ⊔ Y) ^ (j + 1) ⊔ Y ^ (j + 1 + 1) * (X ⊔ Y) ^ i) := by
              gcongr; exact ih (j + 1)
          _ = X ^ (i + 1 + 1) * (X ⊔ Y) ^ (j + 1) ⊔ Y ^ (j + 1 + 1) * (X * (X ⊔ Y) ^ i) := by
              simp only [← add_eq_sup]; ring
          _ ≤ X ^ (i + 1 + 1) * (X ⊔ Y) ^ (j + 1) ⊔ Y ^ (j + 1 + 1) * (X ⊔ Y) ^ (i + 1) := by
              rw [pow_succ' _ i]; gcongr; exact le_sup_left
      · calc Y * (X ⊔ Y) ^ (i + (j + 1) + 1)
            = Y * (X ⊔ Y) ^ (i + 1 + j + 1) := by rw [show i + (j + 1) = i + 1 + j by omega]
          _ ≤ Y * (X ^ (i + 1 + 1) * (X ⊔ Y) ^ j ⊔ Y ^ (j + 1) * (X ⊔ Y) ^ (i + 1)) := by
              gcongr
          _ = X ^ (i + 1 + 1) * (Y * (X ⊔ Y) ^ j) ⊔ Y ^ (j + 1 + 1) * (X ⊔ Y) ^ (i + 1) := by
              simp only [← add_eq_sup]; ring
          _ ≤ X ^ (i + 1 + 1) * (X ⊔ Y) ^ (j + 1) ⊔ Y ^ (j + 1 + 1) * (X ⊔ Y) ^ (i + 1) := by
              rw [pow_succ' _ j]; gcongr; exact le_sup_right

/-- In a commutative algebra, left multiplication by {lean}`c` commutes with products of submodules:
$`M \cdot c(N) = c(M \cdot N)`. -/
theorem mul_map_mulLeft (M N : Submodule R A) (c : A) :
    M * N.map (LinearMap.mulLeft R c) = (M * N).map (LinearMap.mulLeft R c) := by
  rw [map_mulLeft_eq_span_singleton_mul, map_mulLeft_eq_span_singleton_mul, mul_left_comm]

end CommSemiring

end Submodule
