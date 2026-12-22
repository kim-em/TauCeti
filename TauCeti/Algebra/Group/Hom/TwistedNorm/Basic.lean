/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.Associated
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Ring.Hom.Defs
-- `MulAut.conj`, for `MonoidHom.iterate_conj_comp_apply`.
public import Mathlib.Algebra.Group.End
-- `SubmonoidClass`, for `MonoidHom.twistedNorm_mem`.
public import Mathlib.Algebra.Group.Submonoid.Defs
public import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Range
import scripts.DocRoles

set_option doc.verso true

/-!
# Twisted norms

For an endomorphism $`\tau \colon M \to M` of a (possibly noncommutative) monoid $`M`, the $`p`-th
*twisted norm* $`\operatorname{twistedNorm}(\tau, p, \delta)` is the ordered product
$`\delta \cdot \tau(\delta) \cdot \tau^2(\delta) \cdots \tau^{p-1}(\delta)`.

## Main definitions and results

* {forward}`MonoidHom.twistedNorm`: the $`p`-th twisted norm of $`\delta` under
  $`\tau \colon M \to M`.
* {forward}`MonoidHom.twistedNorm_zero` and {forward}`MonoidHom.twistedNorm_succ`: defining
  recurrence.
* {forward}`MonoidHom.twistedNorm_one`: every twisted norm of $`1` is $`1`.
* {forward}`MonoidHom.twistedNorm_mem`: twisted norms of elements of a $`\tau`-stable submonoid lie
  in it.
* {forward}`MonoidHom.iterate_smul_apply_eq_twistedNorm_smul`: the iterates of $`c \cdot \varphi`,
  for a function $`\varphi` that is equivariant along $`\tau`.
* {forward}`MonoidHom.iterate_mul_map_eq_twistedNorm_mul`: the iterates of
  $`x \mapsto c \cdot \tau(x)` are
  $`v \mapsto \operatorname{twistedNorm}(\tau, i, c) \cdot \tau^{[i]}(v)`.
* {forward}`MonoidHom.map_twistedNorm`: a monoid homomorphism intertwining $`\tau` and $`\tau'`
  carries $`\operatorname{twistedNorm}(\tau)` to $`\operatorname{twistedNorm}(\tau')`.
* {forward}`MonoidHom.map_twistedNorm_eq_pow`: a multiplicative map $`f` with $`f \circ \tau = f`
  takes $`\operatorname{twistedNorm}(\tau, r, x)` to $`f x^r`.
* {forward}`MonoidHom.twistedNorm_eq_list_prod_iterate`: the ordered product of iterates.
* {forward}`MonoidHom.twistedNorm_succ'`: the recurrence
  $`N_{p+1}(\delta) = N_p(\delta) \cdot \tau^p(\delta)` at the last factor.
* {forward}`MonoidHom.twistedNorm_add`: $`N_{m+n}(\delta) = N_m(\delta) \cdot \tau^m(N_n(\delta))`.
* {forward}`MonoidHom.twistedNorm_mul`: $`N_{m \cdot n}` for $`\tau` is $`N_n` for $`\tau^m` after
  $`N_m` for $`\tau`.
* {forward}`MonoidHom.iterate_twistedNorm`: the iterates of $`\tau` commute with its twisted norms.
* {forward}`MonoidHom.twistedNorm_mul_eq_pow`: $`N_{m \cdot r}(\delta) = N_m(\delta)^r` when
  $`\tau^m` fixes $`\delta`.
* {forward}`MonoidHom.twistedNorm_mul_mul_inv_apply`: covariance under twisted conjugation.
* {forward}`MonoidHom.twistedNorm_mul_mul_inv_of_apply_eq_self`: conjugation by an element fixed by
  $`\tau` commutes with the twisted norm.
* {forward}`MonoidHom.twistedNorm_inv_mul_apply`: the twisted norm telescopes on a Lang defect.
* {forward}`MonoidHom.iterate_conj_comp_apply`: the iterates of the inner twist
  $`v \mapsto c \cdot \tau(v) \cdot c^{-1}` are
  $`v \mapsto \operatorname{twistedNorm}(\tau, n, c) \cdot \tau^{[n]}(v) \cdot \operatorname{twistedNorm}(\tau, n, c)^{-1}`.
* {forward}`MonoidHom.iterate_conj_comp_eq_iterate`: that inner twist and $`\tau` have the same
  $`m \cdot r`-th iterate when $`\tau^m` fixes $`c` and
  {forward_lean (ns := MonoidHom)}`twistedNorm τ m c ^ r = 1`.
* {forward}`MonoidHom.twistedNorm_eq_prod_iterate`: in a commutative monoid,
  $`\operatorname{twistedNorm}(\tau, p, \delta)` equals $`\prod_{i=0}^{p-1} \tau^{[i]}(\delta)`.
* {forward}`MonoidHom.twistedNorm_ringHom_eq_prod_pow`: for a ring endomorphism
  $`\sigma \colon R \to R` of a commutative semiring, $`\operatorname{twistedNorm}(\sigma, p, x)`
  (with $`\sigma` viewed as a monoid endomorphism of $`R`) equals
  $`\prod_{i=0}^{p-1} (\sigma^i)(x)`.
* {forward}`MonoidHom.isCoprime_of_isCoprime_twistedNorm`: coprimality with a twisted norm of
  positive length descends to the initial factor.
* {forward}`MonoidHom.associated_iterate_mul_prod`: iterated multiplicative telescoping for
  {name}`Associated` under an endomorphism of a commutative monoid.
-/

public section

open Finset

namespace MonoidHom

variable {M N : Type*} [Monoid M] [Monoid N]

/-- The *twisted norm* $`\delta \cdot \tau(\delta) \cdot \tau^2(\delta) \cdots \tau^{p-1}(\delta)`
of an element $`\delta` of a monoid {lean}`M` under an endomorphism {lean}`τ : M →* M`. -/
def twistedNorm (τ : M →* M) : ℕ → M → M
  | 0, _ => 1
  | p + 1, δ => δ * τ (twistedNorm τ p δ)

/-- The $`0`-th twisted norm is $`1`. -/
@[simp]
theorem twistedNorm_zero (τ : M →* M) (δ : M) : twistedNorm τ 0 δ = 1 :=
  (rfl)

/-- The $`(p + 1)`-st twisted norm satisfies $`N_{p+1}(\delta) = \delta \cdot \tau(N_p(\delta))`. -/
@[simp]
theorem twistedNorm_succ (τ : M →* M) (p : ℕ) (δ : M) :
    twistedNorm τ (p + 1) δ = δ * τ (twistedNorm τ p δ) :=
  (rfl)

/-- Every twisted norm of $`1` is $`1`. -/
@[simp]
theorem twistedNorm_one (τ : M →* M) (p : ℕ) : twistedNorm τ p 1 = 1 := by
  induction p with
  | zero => rfl
  | succ p ih => rw [twistedNorm_succ, ih, map_one, one_mul]

/-- If a submonoid {lean}`H` is stable under the endomorphism {lean}`τ`, then every twisted norm
{lean}`twistedNorm τ p δ` of an element $`\delta \in H` lies in {lean}`H`. -/
theorem twistedNorm_mem (τ : M →* M) {S : Type*} [SetLike S M] [SubmonoidClass S M] {H : S}
    (hτ : ∀ x ∈ H, τ x ∈ H) {δ : M} (hδ : δ ∈ H) (p : ℕ) : twistedNorm τ p δ ∈ H := by
  induction p with
  | zero => rw [twistedNorm_zero]; exact one_mem H
  | succ p ih => rw [twistedNorm_succ]; exact mul_mem hδ (hτ _ ih)

/-- Let {lean}`φ` be a function on a set with an action of a monoid {lean}`M`, with
$`\varphi (a \cdot v) = \tau a \cdot \varphi v` for an endomorphism {lean}`τ` of {lean}`M`. The
{lean}`n`-th iterate of $`c \cdot \varphi` is the {lean}`n`-th iterate of {lean}`φ` scaled by the
twisted norm $`c \cdot \tau(c) \cdots \tau^{n-1}(c)`. The monoid need not be commutative. -/
theorem iterate_smul_apply_eq_twistedNorm_smul {V : Type*} [MulAction M V]
    (τ : M →* M) {φ : V → V} (hφ : ∀ (a : M) (v : V), φ (a • v) = τ a • φ v) (c : M) (n : ℕ)
    (v : V) : (c • φ)^[n] v = τ.twistedNorm n c • φ^[n] v := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Function.iterate_succ_apply', ih, Pi.smul_apply, hφ, smul_smul,
      twistedNorm_succ]

/-- The iterates of the twisted multiplication $`x \mapsto c \cdot \tau(x)` are given by the twisted
norms of {lean}`c`: {lean}`(fun x ↦ c * τ x)^[i] v = twistedNorm τ i c * τ^[i] v`. -/
theorem iterate_mul_map_eq_twistedNorm_mul (τ : M →* M) (c : M) (i : ℕ) (v : M) :
    (fun x ↦ c * τ x)^[i] v = twistedNorm τ i c * τ^[i] v := by
  simpa only [smul_eq_mul, Pi.smul_def] using
    τ.iterate_smul_apply_eq_twistedNorm_smul (φ := τ)
      (fun a b ↦ by rw [smul_eq_mul, smul_eq_mul, map_mul]) c i v

/-- A monoid homomorphism {lean}`f : M →* N` intertwining {lean}`τ : M →* M` and {lean}`τ' : N →* N`
carries {lean}`twistedNorm τ` to {lean}`twistedNorm τ'`. -/
theorem map_twistedNorm (f : M →* N) {τ : M →* M} {τ' : N →* N}
    (h : ∀ x : M, f (τ x) = τ' (f x)) (p : ℕ) (δ : M) :
    f (twistedNorm τ p δ) = twistedNorm τ' p (f δ) := by
  induction p with
  | zero => simp
  | succ p ih => rw [twistedNorm_succ, twistedNorm_succ, map_mul, h, ih]

/-- A multiplicative map {lean}`f` with {lean}`f (τ x) = f x` for all {lean}`x` takes the
{lean}`r`-th twisted norm of {lean}`x` under {lean}`τ` to {lean}`f x ^ r`. -/
theorem map_twistedNorm_eq_pow {F : Type*} [FunLike F M N] [MonoidHomClass F M N] (f : F)
    {τ : M →* M} (h : ∀ x, f (τ x) = f x) (r : ℕ) (x : M) :
    f (twistedNorm τ r x) = f x ^ r := by
  induction r with
  | zero => simp
  | succ r ih => rw [twistedNorm_succ, _root_.map_mul, h, ih, pow_succ']

/-- The twisted norm is the ordered product of the first {lean}`n` iterates. -/
theorem twistedNorm_eq_list_prod_iterate (τ : M →* M) (n : ℕ) (δ : M) :
    τ.twistedNorm n δ = ((List.range n).map fun k ↦ (⇑τ)^[k] δ).prod := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [twistedNorm_succ, ih, map_list_prod, List.prod_range_succ', List.map_map]
    simp only [Function.iterate_zero_apply, Function.iterate_succ_apply']
    rfl

/-- The $`(p + 1)`-st twisted norm satisfies the recurrence
$`N_{p+1}(\delta) = N_p(\delta) \cdot \tau^p(\delta)` at its last factor. -/
theorem twistedNorm_succ' (τ : M →* M) (p : ℕ) (δ : M) :
    τ.twistedNorm (p + 1) δ = τ.twistedNorm p δ * (⇑τ)^[p] δ := by
  simp only [twistedNorm_eq_list_prod_iterate, List.prod_range_succ]

/-- The twisted norm of length $`m + n` is the norm of length {lean}`m` times the {lean}`m`-th
iterate of the norm of length {lean}`n`: $`N_{m+n}(\delta) = N_m(\delta) \cdot \tau^m(N_n(\delta))`.
-/
theorem twistedNorm_add (τ : M →* M) (m n : ℕ) (δ : M) :
    τ.twistedNorm (m + n) δ = τ.twistedNorm m δ * (⇑τ)^[m] (τ.twistedNorm n δ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_add, twistedNorm_succ, ih, map_mul, twistedNorm_succ, mul_assoc,
      Function.iterate_succ_apply']

/-- *The twisted norm of a twisted norm.* The twisted norm of length $`m \cdot n` under {lean}`τ` is
the twisted norm of length {lean}`n`, under the iterate $`\tau^m`, of the twisted norm of length
{lean}`m` under {lean}`τ`. So the multiplier of an iterated twisted endomorphism can be computed in
two stages. -/
theorem twistedNorm_mul (τ : Monoid.End M) (m n : ℕ) (δ : M) :
    twistedNorm τ (m * n) δ = twistedNorm (τ ^ m : Monoid.End M) n (twistedNorm τ m δ) := by
  induction n with
  | zero => exact (twistedNorm_zero _ _).trans (twistedNorm_zero _ _).symm
  | succ n ih =>
    -- `Monoid.End M` is `M →* M` by definition, with the same coercion to functions. The first step
    -- uses this, because `twistedNorm_add` has the iterates of `τ` as a map of type `M →* M`.
    calc twistedNorm τ (m * (n + 1)) δ
        = twistedNorm τ m δ * (⇑τ)^[m] (twistedNorm τ (m * n) δ) := by
          rw [Nat.mul_succ, Nat.add_comm]
          exact twistedNorm_add τ m (m * n) δ
      _ = twistedNorm τ m δ *
            (τ ^ m : Monoid.End M) (twistedNorm (τ ^ m : Monoid.End M) n (twistedNorm τ m δ)) := by
          rw [ih, Monoid.End.coe_pow]
      _ = twistedNorm (τ ^ m : Monoid.End M) (n + 1) (twistedNorm τ m δ) :=
          (twistedNorm_succ _ n _).symm

/-- The iterates of {lean}`τ` commute with the twisted norms of {lean}`τ`. -/
theorem iterate_twistedNorm (τ : M →* M) (m n : ℕ) (δ : M) :
    (⇑τ)^[m] (τ.twistedNorm n δ) = τ.twistedNorm n ((⇑τ)^[m] δ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, map_twistedNorm τ fun _ ↦ rfl,
      Function.iterate_succ_apply']

/-- If $`\tau^m` fixes {lean}`δ`, the twisted norm of {lean}`δ` of length $`m \cdot r` is the
{lean}`r`-th power of its twisted norm of length {lean}`m`. -/
theorem twistedNorm_mul_eq_pow (τ : M →* M) {m : ℕ} {δ : M} (hδ : (⇑τ)^[m] δ = δ) (r : ℕ) :
    τ.twistedNorm (m * r) δ = τ.twistedNorm m δ ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.mul_succ, add_comm, twistedNorm_add, iterate_twistedNorm, hδ, ih, pow_succ']

/-- The norm carries a twist by {lean}`y` for {lean}`τ` to a twist by {lean}`y` for the {lean}`n`-th
iterate of {lean}`τ`. -/
theorem twistedNorm_mul_mul_inv_apply {G : Type*} [Group G] (τ : G →* G) (n : ℕ) (y δ : G) :
    τ.twistedNorm n (y * δ * (τ y)⁻¹) = y * τ.twistedNorm n δ * ((⇑τ)^[n] y)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [twistedNorm_succ, ih, Function.iterate_succ_apply', map_mul, map_inv]
    simp [mul_assoc]

/-- Conjugation by an element fixed by {lean}`τ` commutes with the twisted norm for {lean}`τ`. -/
theorem twistedNorm_mul_mul_inv_of_apply_eq_self {G : Type*} [Group G] (τ : G →* G) {y : G}
    (hy : τ y = y) (n : ℕ) (δ : G) :
    τ.twistedNorm n (y * δ * y⁻¹) = y * τ.twistedNorm n δ * y⁻¹ := by
  simpa only [hy, Function.iterate_fixed hy] using twistedNorm_mul_mul_inv_apply τ n y δ

/-- The twisted norm of the left Lang defect {lean}`x⁻¹ * τ x` telescopes to the defect for
$`\tau^n`. -/
@[simp] theorem twistedNorm_inv_mul_apply {G : Type*} [Group G] (τ : G →* G) (n : ℕ) (x : G) :
    τ.twistedNorm n (x⁻¹ * τ x) = x⁻¹ * (⇑τ)^[n] x := by
  rw [twistedNorm_eq_list_prod_iterate]
  simpa only [div_eq_mul_inv, inv_inv, Function.iterate_zero_apply, Function.iterate_succ_apply,
    iterate_map_mul, iterate_map_inv] using List.prod_range_div' n (fun k ↦ ((⇑τ)^[k] x)⁻¹)

/-- The iterates of the inner twist $`v \mapsto c \cdot \tau(v) \cdot c^{-1}` of an endomorphism
{lean}`τ` of a group are its iterates conjugated by the twisted norms of {lean}`c`:
$`(v \mapsto c \cdot \tau(v) \cdot c^{-1})^{[n]}(v) = N_n(c) \cdot \tau^n(v) \cdot N_n(c)^{-1}`. -/
theorem iterate_conj_comp_apply {G : Type*} [Group G] (τ : G →* G) (c : G) (n : ℕ) (v : G) :
    (⇑((MulAut.conj c).toMonoidHom.comp τ))^[n] v =
      τ.twistedNorm n c * (⇑τ)^[n] v * (τ.twistedNorm n c)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    simp [twistedNorm_succ, mul_assoc]

/-- If $`\tau^m` fixes {lean}`c` and the twisted norm $`N_m(c)` has {lean}`r`-th power $`1`, the
inner twist $`v \mapsto c \cdot \tau(v) \cdot c^{-1}` of {lean}`τ` has the same $`m \cdot r`-th
iterate as {lean}`τ`. -/
theorem iterate_conj_comp_eq_iterate {G : Type*} [Group G] (τ : G →* G) {c : G} {m r : ℕ}
    (hc : (⇑τ)^[m] c = c) (hr : τ.twistedNorm m c ^ r = 1) :
    (⇑((MulAut.conj c).toMonoidHom.comp τ))^[m * r] = (⇑τ)^[m * r] :=
  funext fun v ↦ by
    rw [iterate_conj_comp_apply, twistedNorm_mul_eq_pow τ hc, hr, one_mul, inv_one, mul_one]

/-- In a commutative monoid, the twisted norm equals {lean}`∏ i ∈ range p, τ^[i] δ`. -/
theorem twistedNorm_eq_prod_iterate {C : Type*} [CommMonoid C] (τ : C →* C) (p : ℕ) (δ : C) :
    twistedNorm τ p δ = ∏ i ∈ range p, τ^[i] δ := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [twistedNorm_succ]
    simp [ih, map_prod, prod_range_succ', mul_comm, Function.iterate_succ_apply']

/-- For a ring endomorphism {lean}`σ` of a commutative semiring, the twisted norm equals
{lean}`∏ i ∈ range p, (σ ^ i) x`. -/
theorem twistedNorm_ringHom_eq_prod_pow {R : Type*} [CommSemiring R] (σ : R →+* R) (p : ℕ)
    (x : R) :
    twistedNorm (σ : R →* R) p x = ∏ i ∈ range p, (σ ^ i) x := by
  rw [twistedNorm_eq_prod_iterate]
  refine prod_congr rfl fun i _ ↦ ?_
  simp [RingHom.coe_pow]

/-- Coprimality of {lean}`a` with a twisted norm of positive length descends to {lean}`z`. -/
theorem isCoprime_of_isCoprime_twistedNorm {R : Type*} [CommSemiring R] {τ : R →* R} {p : ℕ}
    (hp : 0 < p) {a z : R} (h : IsCoprime a (τ.twistedNorm p z)) : IsCoprime a z := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  rw [twistedNorm_succ] at h
  exact h.of_mul_right_left

/-- Iterated multiplicative telescoping: if an endomorphism {lean}`φ` of a commutative monoid sends
{lean}`τ` to {lean}`μ` and {lean}`μ` is associated to $`\tau \cdot e`, then $`\varphi^a \mu` is
associated to {lean}`τ * ∏ b ∈ Finset.range (a + 1), φ^[b] e` for every $`a : \mathbb{N}`. -/
theorem associated_iterate_mul_prod {R : Type*} [CommMonoid R] (φ : R →* R) {μ τ e : R}
    (hφτ : φ τ = μ) (hassoc : Associated μ (τ * e)) (a : ℕ) :
    Associated (φ^[a] μ) (τ * ∏ b ∈ Finset.range (a + 1), φ^[b] e) := by
  let ψ : Associates R →* Associates R := Associates.map φ
  have hmk : ∀ k (r : R), ψ^[k] (Associates.mk r) = Associates.mk (φ^[k] r) := fun k r ↦
    (Function.Semiconj.iterate_right (fun x ↦ Associates.map_mk φ x) k r).symm
  have hτ : ψ (Associates.mk τ) = Associates.mk τ * Associates.mk e := by
    rw [Associates.map_mk, hφτ, Associates.mk_mul_mk]
    exact Associates.mk_eq_mk_iff_associated.mpr hassoc
  have hsc : Function.Semiconj (Associates.mk τ * ·) (fun y ↦ Associates.mk e * ψ y) ψ :=
    fun y ↦ by simp only [map_mul, hτ]; ac_rfl
  have hiter := hsc.iterate_right (a + 1) 1
  rw [mul_one, ψ.iterate_mul_map_eq_twistedNorm_mul, ψ.twistedNorm_eq_prod_iterate,
    iterate_map_one, mul_one, hmk, Function.iterate_succ_apply, hφτ] at hiter
  simp_rw [hmk, Associates.finsetProd_mk] at hiter
  rw [Associates.mk_mul_mk] at hiter
  exact Associates.mk_eq_mk_iff_associated.mp hiter.symm

end MonoidHom
