/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Homomorphisms out of $`\mathbb{Z}/N\mathbb{Z}` and $`(\mathbb{Z}/N\mathbb{Z})^2`

A homomorphism $`\mathbb{Z}/N\mathbb{Z} \to G` to a monoid $`G` is determined by the image of $`1`,
which is an element of $`G` killed by $`N` (and a unit when $`N = 0`), and every such element
arises: {name}`ZMod.lift` descends its powers to $`\mathbb{Z}/N\mathbb{Z}`
({forward}`TauCeti.zmodLift`, valid for all $`N : \mathbb{N}` including $`N = 0`). For $`N \ne 0`
and a monoid $`G`, this gives an equivalence {forward}`TauCeti.zmodMonoidHomEquiv` applied to $`G`.
Likewise, for $`N \ne 0` and a commutative monoid $`G`, a homomorphism from
$`(\mathbb{Z}/N\mathbb{Z})^2` to $`G` is determined by the pair of images of $`(1, 0)` and
$`(0, 1)`, both killed by $`N`. The groups $`\mathbb{Z}/N\mathbb{Z}` and
$`(\mathbb{Z}/N\mathbb{Z})^2` are written multiplicatively, as
{forward_lean}`Multiplicative (ZMod N)` and {forward_lean}`Multiplicative (ZMod N × ZMod N)`.

Additively, an element $`x` of an additive group $`X` killed by $`N` (with $`hx` a proof of this)
gives the homomorphism {forward}`ZMod.liftOfNsmulEqZero` applied to $`x` and $`hx`, of type
{forward_lean}`ZMod N →+ X`, sending $`1` to $`x`. A homomorphism $`f` out of
{forward_lean}`B × ZMod N` sends $`(b, c)` to $`f(b, 0) + \operatorname{val}(c) \cdot f(0, 1)`
({forward}`AddMonoidHom.apply_prod_zmod`), and $`f(0, 1)` is killed by $`N`
({forward}`AddMonoidHom.nsmul_apply_zero_one`).

Two injectivity criteria close the file. A homomorphism out of $`(\mathbb{Z}/3\mathbb{Z})^2` is
injective when four representatives of its nonzero elements up to sign avoid the kernel. In an
additive commutative group, an element of order $`2` and an element of order $`4` whose double is a
different element of order $`2` generate a copy of
$`\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/4\mathbb{Z}`; this is how a subgroup
$`\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/4\mathbb{Z}` of the points of an elliptic curve is
exhibited from a point of order $`4` and an independent point of order $`2`.

## Main definitions

* {forward}`ZMod.liftOfNsmulEqZero`: the homomorphism from {forward_lean}`ZMod N` to $`X` sending
  $`1` to $`x` when $`N \cdot x = 0`.
* {forward}`TauCeti.zmodLift`: the homomorphism from {forward_lean}`Multiplicative (ZMod N)` to $`G`
  sending {forward_lean (ns := Multiplicative)}`ofAdd 1` to $`g` when $`g^N = 1` and
  $`N = 0 \Rightarrow \operatorname{IsUnit}(g)` (for arbitrary $`N : \mathbb{N}` and any
  {forward_lean}`[Monoid G]`).
* {forward}`TauCeti.zmodMonoidHomEquiv` applied to $`G`: the homomorphisms from
  $`\mathbb{Z}/N\mathbb{Z}` to $`G` are the elements of $`G` killed by $`N`.
* {forward}`TauCeti.zmodProdMonoidHomEquiv` applied to $`G`: the homomorphisms from
  $`(\mathbb{Z}/N\mathbb{Z})^2` to $`G` are the pairs of elements of $`G` killed by $`N`.

## Main results

* {forward}`AddMonoidHom.apply_prod_zmod`, {forward}`AddMonoidHom.nsmul_apply_zero_one`: a
  homomorphism out of {forward_lean}`B × ZMod N` is determined by its restriction to $`B` and the
  image of $`(0, 1)`, which is killed by $`N`.
* {forward}`ZMod.liftOfNsmulEqZero_intCast`, {forward}`ZMod.liftOfNsmulEqZero_apply`:
  {forward}`ZMod.liftOfNsmulEqZero` applied to $`x` and $`hx` sends the class of an integer $`m` to
  $`m \cdot x`, and $`c` to $`\operatorname{val}(c) \cdot x`.
* {forward}`Multiplicative.mem_zpowers_ofAdd_one`: the element $`1` generates
  $`\mathbb{Z}/N\mathbb{Z}`.
* {forward}`Multiplicative.ofAdd_one_pow`, {forward}`Multiplicative.ofAdd_natCast`,
  {forward}`Multiplicative.ofAdd_intCast`: power and cast identities for
  {forward_lean (ns := Multiplicative)}`ofAdd`.
* {forward}`MonoidHom.ext_mzmod`: two monoid homomorphisms out of
  {forward_lean}`Multiplicative (ZMod N)` agreeing on {forward_lean (ns := Multiplicative)}`ofAdd 1`
  are equal (for arbitrary $`N : \mathbb{N}`).
* {forward}`TauCeti.zmodLift_ofAdd_one`, {forward}`TauCeti.zmodLift_ofAdd_natCast`,
  {forward}`TauCeti.zmodLift_ofAdd_intCast`: evaluation of
  {forward (full := TauCeti.zmodLift)}`zmodLift` at $`1` and integer/natural casts.
* {forward}`TauCeti.zmodMonoidHomEquiv_symm_apply` and
  {forward}`TauCeti.zmodProdMonoidHomEquiv_symm_apply`: the homomorphism of $`g` sends $`a` to
  $`g^{\operatorname{val}(a)}`, and that of $`(g, h)` sends $`(a, b)` to
  $`g^{\operatorname{val}(a)} \cdot h^{\operatorname{val}(b)}`.
* {forward}`TauCeti.injective_zmod_three_prod_iff`: a homomorphism from
  $`(\mathbb{Z}/3\mathbb{Z})^2` to $`G` is injective exactly when $`(1, 0)`, $`(0, 1)`, $`(1, 1)`
  and $`(-1, 1)` are not in its kernel.
* {forward}`TauCeti.exists_injective_zmod_two_prod_zmod_four`: in an additive commutative group, an
  element $`T` of order $`2` and an element $`Q` of order $`4` with $`T \ne 2 \cdot Q` are the
  images of $`(1, 0)` and $`(0, 1)` under an injective homomorphism from
  $`\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/4\mathbb{Z}` to $`G`.
-/

public section

variable {N : ℕ}

/-- Additive homomorphisms from {lean}`ZMod N` are determined by the image of $`1`. -/
theorem AddMonoidHom.ext_zmod {A : Type*} [AddMonoid A] {f g : ZMod N →+ A}
    (h : f 1 = g 1) : f = g := by
  apply (AddMonoidHom.cancel_right (f := Int.castAddHom (ZMod N)) ZMod.intCast_surjective).mp
  apply AddMonoidHom.ext_int
  simpa only [AddMonoidHom.comp_apply, Int.coe_castAddHom, Int.cast_one] using h

/-- A homomorphism out of {lean}`B × ZMod N` is determined by its restriction to {lean}`B` and the
image of $`(0, 1)`. -/
theorem AddMonoidHom.apply_prod_zmod {B X : Type*} [AddMonoid B] [AddCommMonoid X] [NeZero N]
    (f : B × ZMod N →+ X) (b : B) (c : ZMod N) :
    f (b, c) = f.comp (AddMonoidHom.inl B (ZMod N)) b + c.val • f (0, 1) := by
  rw [← map_nsmul, AddMonoidHom.comp_apply, ← map_add]
  congr 1
  ext <;> simp

/-- A homomorphism out of {lean}`B × ZMod N` sends $`(0, 1)` to an element killed by {lean}`N`. -/
theorem AddMonoidHom.nsmul_apply_zero_one {B X : Type*} [AddMonoid B] [AddMonoid X]
    (f : B × ZMod N →+ X) : N • f (0, 1) = 0 := by
  rw [← map_nsmul]
  simp [Prod.mk_zero_zero]

namespace ZMod

variable {X : Type*} [AddGroup X]

/-- The homomorphism {lean}`ZMod N →+ X` sending $`1` to an element {lean}`x` killed by {lean}`N`.
-/
def liftOfNsmulEqZero (x : X) (hx : N • x = 0) : ZMod N →+ X :=
  lift N ⟨zmultiplesHom X x, by rw [zmultiplesHom_apply, natCast_zsmul, hx]⟩

/-- {lean}`liftOfNsmulEqZero x hx` sends the class of an integer {lean}`m` to $`m \cdot x`. -/
@[simp]
theorem liftOfNsmulEqZero_intCast (x : X) (hx : N • x = 0) (m : ℤ) :
    liftOfNsmulEqZero x hx m = m • x := by
  rw [liftOfNsmulEqZero, lift_coe, zmultiplesHom_apply]

/-- {lean}`liftOfNsmulEqZero x hx` sends $`1` to {lean}`x`. -/
@[simp]
theorem liftOfNsmulEqZero_one (x : X) (hx : N • x = 0) : liftOfNsmulEqZero x hx 1 = x := by
  simpa using liftOfNsmulEqZero_intCast x hx 1

/-- For $`N \ne 0`, {lean}`liftOfNsmulEqZero x hx` sends {lean}`c` to {lean}`c.val • x`. -/
theorem liftOfNsmulEqZero_apply [NeZero N] (x : X) (hx : N • x = 0) (c : ZMod N) :
    liftOfNsmulEqZero x hx c = c.val • x := by
  rw [← natCast_zsmul, ← liftOfNsmulEqZero_intCast x hx, Int.cast_natCast, natCast_zmod_val]

/-- The values of {lean}`liftOfNsmulEqZero x hx` are multiples of {lean}`x`. -/
theorem liftOfNsmulEqZero_mem_zmultiples (x : X) (hx : N • x = 0) (c : ZMod N) :
    liftOfNsmulEqZero x hx c ∈ AddSubgroup.zmultiples x := by
  obtain ⟨m, rfl⟩ := intCast_surjective c
  rw [liftOfNsmulEqZero_intCast]
  exact AddSubgroup.zsmul_mem_zmultiples x m

end ZMod

/-- The standard generator $`1` of $`\mathbb{Z}/N\mathbb{Z}`, written multiplicatively, generates
the group. -/
theorem Multiplicative.mem_zpowers_ofAdd_one (x : Multiplicative (ZMod N)) :
    x ∈ Subgroup.zpowers (.ofAdd 1) :=
  ⟨x.toAdd.cast, by simp [← ofAdd_zsmul]⟩

/-- The generator {forward_lean (ns := Multiplicative)}`ofAdd 1` of {lean}`Multiplicative (ZMod N)`
has {lean}`N`-th power $`1`. -/
theorem Multiplicative.ofAdd_one_pow :
    (.ofAdd (1 : ZMod N) : Multiplicative (ZMod N)) ^ N = 1 := by
  rw [← ofAdd_nsmul, nsmul_one, ZMod.natCast_self, ofAdd_zero]

/-- The element {forward_lean (ns := Multiplicative)}`ofAdd (k : ZMod N)` for $`k : \mathbb{N}`
equals {forward_lean (ns := Multiplicative)}`(ofAdd 1) ^ k`. -/
theorem Multiplicative.ofAdd_natCast (k : ℕ) :
    (.ofAdd (k : ZMod N) : Multiplicative (ZMod N)) = (.ofAdd 1) ^ k := by
  rw [← nsmul_one k, ofAdd_nsmul]

/-- The element {forward_lean (ns := Multiplicative)}`ofAdd (k : ZMod N)` for $`k : \mathbb{Z}`
equals {forward_lean (ns := Multiplicative)}`(ofAdd 1) ^ k`. -/
theorem Multiplicative.ofAdd_intCast (k : ℤ) :
    (.ofAdd (k : ZMod N) : Multiplicative (ZMod N)) = (.ofAdd 1) ^ k := by
  rw [← zsmul_one k, ofAdd_zsmul]

/-- Two monoid homomorphisms out of {lean}`Multiplicative (ZMod N)` that agree on the generator
{forward_lean (ns := Multiplicative)}`ofAdd 1` are equal. -/
theorem MonoidHom.ext_mzmod {G : Type*} [Monoid G] {f g : Multiplicative (ZMod N) →* G}
    (h : f (.ofAdd 1) = g (.ofAdd 1)) : f = g :=
  MonoidHom.eq_of_eqOn_dense
    (by
      rw [← Subgroup.zpowers_eq_closure, eq_top_iff]
      exact fun x _ ↦ Multiplicative.mem_zpowers_ofAdd_one x)
    (by rintro _ rfl; exact h)

namespace TauCeti

/-- The homomorphism {lean}`Multiplicative (ZMod N) →* G` sending
{forward_lean (ns := Multiplicative)}`ofAdd 1` to an element {lean}`g` of a monoid {lean}`G` killed
by {lean}`N` and invertible when $`N = 0` (valid for all $`N : \mathbb{N}`, including $`N = 0`). -/
noncomputable def zmodLift {G : Type*} [Monoid G] (g : G) (hg : g ^ N = 1)
    (hu : N = 0 → IsUnit g) : Multiplicative (ZMod N) →* G :=
  let hunit : IsUnit g := (eq_or_ne N 0).elim hu (IsUnit.of_pow_eq_one hg)
  (Units.coeHom G).comp
    (ZMod.lift N ⟨zmultiplesHom _ (.ofMul hunit.unit), by
      have huN : hunit.unit ^ N = 1 := Units.ext (by simp [hg])
      rw [zmultiplesHom_apply, natCast_zsmul, ← ofMul_pow, huN, ofMul_one]⟩).toMultiplicativeLeft

/-- {name}`zmodLift` sends the generator {forward_lean (ns := Multiplicative)}`ofAdd 1` to
{lean}`g`. -/
@[simp]
theorem zmodLift_ofAdd_one {G : Type*} [Monoid G] (g : G) (hg : g ^ N = 1)
    (hu : N = 0 → IsUnit g) : zmodLift g hg hu (.ofAdd 1) = g := by
  rw [zmodLift, MonoidHom.comp_apply, AddMonoidHom.toMultiplicativeLeft_apply_apply, toAdd_ofAdd,
    ← Int.cast_one, ZMod.lift_coe]
  simp

/-- {name}`zmodLift` sends {forward_lean (ns := Multiplicative)}`ofAdd (k : ZMod N)` for
$`k : \mathbb{N}` to $`g^k`. -/
@[simp]
theorem zmodLift_ofAdd_natCast {G : Type*} [Monoid G] (g : G) (hg : g ^ N = 1)
    (hu : N = 0 → IsUnit g) (k : ℕ) : zmodLift g hg hu (.ofAdd (k : ZMod N)) = g ^ k := by
  rw [Multiplicative.ofAdd_natCast, map_pow, zmodLift_ofAdd_one]

/-- {name}`zmodLift` sends {forward_lean (ns := Multiplicative)}`ofAdd (k : ZMod N)` for
$`k : \mathbb{Z}` to $`g^k`. -/
@[simp]
theorem zmodLift_ofAdd_intCast {G : Type*} [DivisionMonoid G] (g : G) (hg : g ^ N = 1)
    (hu : N = 0 → IsUnit g) (k : ℤ) : zmodLift g hg hu (.ofAdd (k : ZMod N)) = g ^ k := by
  rw [Multiplicative.ofAdd_intCast, map_zpow, zmodLift_ofAdd_one]

variable [NeZero N]

variable (N) in
/-- *Homomorphisms from $`\mathbb{Z}/N\mathbb{Z}` to $`G` are the elements of {lean}`G` killed by
{lean}`N`*, through the image of $`1`. -/
noncomputable def zmodMonoidHomEquiv (G : Type*) [Monoid G] :
    (Multiplicative (ZMod N) →* G) ≃ {g : G // g ^ N = 1} where
  toFun φ := ⟨φ (.ofAdd 1), by rw [← map_pow, Multiplicative.ofAdd_one_pow, map_one]⟩
  invFun g := zmodLift g.val g.property (absurd · (NeZero.ne N))
  left_inv φ := MonoidHom.ext_mzmod (by simp)
  right_inv g := Subtype.ext (zmodLift_ofAdd_one g.val g.property _)

/-- The element of {lean}`G` of a monoid homomorphism {lean}`φ` from $`\mathbb{Z}/N\mathbb{Z}` to
{lean}`G` is {lean}`φ 1`. -/
@[simp]
theorem coe_zmodMonoidHomEquiv_apply {G : Type*} [Monoid G] (φ : Multiplicative (ZMod N) →* G) :
    (zmodMonoidHomEquiv N G φ : G) = φ (.ofAdd 1) :=
  (rfl)

/-- The homomorphism associated to an element killed by {lean}`N` sends $`1` to that element,
including when $`N = 1`. -/
theorem zmodMonoidHomEquiv_symm_apply_ofAdd_one {G : Type*} [Monoid G]
    (g : {g : G // g ^ N = 1}) : (zmodMonoidHomEquiv N G).symm g (.ofAdd 1) = g.val := by
  rw [← coe_zmodMonoidHomEquiv_apply, Equiv.apply_symm_apply]

/-- The homomorphism from $`\mathbb{Z}/N\mathbb{Z}` to $`G` of an element {lean}`g` killed by
{lean}`N` sends {lean}`a` to $`g^{\operatorname{val}(a)}`. -/
@[simp]
theorem zmodMonoidHomEquiv_symm_apply {G : Type*} [Monoid G] (g : {g : G // g ^ N = 1})
    (a : ZMod N) : (zmodMonoidHomEquiv N G).symm g (.ofAdd a) = g.val ^ a.val := by
  nth_rw 1 [← ZMod.natCast_zmod_val a]
  rw [Multiplicative.ofAdd_natCast, map_pow, zmodMonoidHomEquiv_symm_apply_ofAdd_one]

variable (N) in
/-- *Homomorphisms from $`(\mathbb{Z}/N\mathbb{Z})^2` to $`G` are the pairs of elements of {lean}`G`
killed by {lean}`N`*, through the images of $`(1, 0)` and $`(0, 1)`. -/
noncomputable def zmodProdMonoidHomEquiv (G : Type*) [CommMonoid G] :
    (Multiplicative (ZMod N × ZMod N) →* G) ≃ {g : G // g ^ N = 1} × {g : G // g ^ N = 1} where
  toFun φ := (zmodMonoidHomEquiv N G (φ.comp (AddMonoidHom.inl _ _).toMultiplicative),
    zmodMonoidHomEquiv N G (φ.comp (AddMonoidHom.inr _ _).toMultiplicative))
  invFun g :=
    ((AddMonoidHom.toMultiplicativeLeft.symm
        (zmodLift g.1.val g.1.property (absurd · (NeZero.ne N)))).coprod
      (AddMonoidHom.toMultiplicativeLeft.symm
        (zmodLift g.2.val g.2.property (absurd · (NeZero.ne N))))).toMultiplicativeLeft
  left_inv φ := by
    refine MonoidHom.ext fun z ↦ ?_
    obtain ⟨a, b, rfl⟩ : ∃ a b : ℕ, z = .ofAdd ((a : ZMod N), (b : ZMod N)) :=
      ⟨z.toAdd.1.val, z.toAdd.2.val, by simp⟩
    have hab : ((a : ZMod N), (b : ZMod N)) = a • (1, 0) + b • (0, 1) := by ext <;> simp
    rw [hab, ofAdd_add, ofAdd_nsmul, ofAdd_nsmul, map_mul, map_pow, map_pow]
    simp
  right_inv g := by
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_) <;> simp

/-- The first element of {lean}`G` of a monoid homomorphism {lean}`φ` from
$`(\mathbb{Z}/N\mathbb{Z})^2` to {lean}`G` is {lean}`φ (1, 0)`. -/
@[simp]
theorem coe_zmodProdMonoidHomEquiv_apply_fst {G : Type*} [CommMonoid G]
    (φ : Multiplicative (ZMod N × ZMod N) →* G) :
    ((zmodProdMonoidHomEquiv N G φ).1 : G) = φ (.ofAdd (1, 0)) :=
  (rfl)

/-- The second element of {lean}`G` of a monoid homomorphism {lean}`φ` from
$`(\mathbb{Z}/N\mathbb{Z})^2` to {lean}`G` is {lean}`φ (0, 1)`. -/
@[simp]
theorem coe_zmodProdMonoidHomEquiv_apply_snd {G : Type*} [CommMonoid G]
    (φ : Multiplicative (ZMod N × ZMod N) →* G) :
    ((zmodProdMonoidHomEquiv N G φ).2 : G) = φ (.ofAdd (0, 1)) :=
  (rfl)

/-- The homomorphism from $`(\mathbb{Z}/N\mathbb{Z})^2` to $`G` of a pair $`(g, h)` of elements
killed by {lean}`N` sends $`(a, b)` to $`g^{\operatorname{val}(a)} \cdot h^{\operatorname{val}(b)}`.
-/
@[simp]
theorem zmodProdMonoidHomEquiv_symm_apply {G : Type*} [CommMonoid G]
    (g : {g : G // g ^ N = 1} × {g : G // g ^ N = 1}) (a b : ZMod N) :
    (zmodProdMonoidHomEquiv N G).symm g (.ofAdd (a, b)) = g.1.val ^ a.val * g.2.val ^ b.val := by
  have h1 : (zmodProdMonoidHomEquiv N G).symm g (.ofAdd (1, 0)) = g.1.val := by
    rw [← coe_zmodProdMonoidHomEquiv_apply_fst, Equiv.apply_symm_apply]
  have h2 : (zmodProdMonoidHomEquiv N G).symm g (.ofAdd (0, 1)) = g.2.val := by
    rw [← coe_zmodProdMonoidHomEquiv_apply_snd, Equiv.apply_symm_apply]
  have hab : (a, b) = a.val • (1, 0) + b.val • (0, 1) := by ext <;> simp
  rw [hab, ofAdd_add, ofAdd_nsmul, ofAdd_nsmul, map_mul, map_pow, map_pow, h1, h2]

/-- *Injectivity on $`(\mathbb{Z}/3\mathbb{Z})^2`.* A monoid homomorphism {lean}`ψ` from
$`(\mathbb{Z}/3\mathbb{Z})^2` to {lean}`G` is injective exactly when $`(1, 0)`, $`(0, 1)`,
$`(1, 1)` and $`(-1, 1)` are not in its kernel: every nonzero element of
$`(\mathbb{Z}/3\mathbb{Z})^2` is one of these four or its negative. -/
theorem injective_zmod_three_prod_iff {G : Type*} [MulOneClass G]
    (ψ : Multiplicative (ZMod 3 × ZMod 3) →* G) :
    Function.Injective ψ ↔ ψ (.ofAdd (1, 0)) ≠ 1 ∧ ψ (.ofAdd (0, 1)) ≠ 1 ∧
      ψ (.ofAdd (1, 1)) ≠ 1 ∧ ψ (.ofAdd (-1, 1)) ≠ 1 := by
  rw [injective_iff_map_eq_one]
  refine ⟨fun h ↦ ⟨fun e ↦ absurd (h _ e) (by decide), fun e ↦ absurd (h _ e) (by decide),
    fun e ↦ absurd (h _ e) (by decide), fun e ↦ absurd (h _ e) (by decide)⟩,
    fun ⟨h₁, h₂, h₃, h₄⟩ z hz ↦ ?_⟩
  have hp : ∀ p : ZMod 3 × ZMod 3, p = 0 ∨ p = (1, 0) ∨ p = -(1, 0) ∨ p = (0, 1) ∨
      p = -(0, 1) ∨ p = (1, 1) ∨ p = -(1, 1) ∨ p = (-1, 1) ∨ p = -(-1, 1) := by
    decide
  obtain ⟨p, rfl⟩ : ∃ p, Multiplicative.ofAdd p = z := ⟨z.toAdd, rfl⟩
  rcases hp p with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ofAdd_zero
  all_goals first
    | contradiction
    | rw [ofAdd_neg, ← MonoidHom.mem_ker, inv_mem_iff, MonoidHom.mem_ker] at hz; contradiction

/-- *A copy of $`\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/4\mathbb{Z}`.* In an additive commutative
group, let {lean}`T` be killed by $`2` and {lean}`Q` by $`4`, with $`T \ne 0`, $`2 \cdot Q \ne 0`
and $`T \ne 2 \cdot Q`. Then the homomorphism from
$`\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/4\mathbb{Z}` to $`G` sending $`(1, 0)` to {lean}`T` and
$`(0, 1)` to {lean}`Q` is injective, so {lean}`T` and {lean}`Q` generate a subgroup of order $`8`.
-/
theorem exists_injective_zmod_two_prod_zmod_four {G : Type*} [AddCommGroup G] {T Q : G}
    (hT : 2 • T = 0) (hQ : 4 • Q = 0) (hT₀ : T ≠ 0) (hQ₂ : 2 • Q ≠ 0) (hTQ : T ≠ 2 • Q) :
    ∃ f : ZMod 2 × ZMod 4 →+ G, Function.Injective f ∧ f (1, 0) = T ∧ f (0, 1) = Q := by
  let f : ZMod 2 × ZMod 4 →+ G :=
    (ZMod.lift 2 ⟨zmultiplesHom G T, by rw [zmultiplesHom_apply, natCast_zsmul, hT]⟩).coprod
      (ZMod.lift 4 ⟨zmultiplesHom G Q, by rw [zmultiplesHom_apply, natCast_zsmul, hQ]⟩)
  have h₁ : f (1, 0) = T := by
    simpa [f, AddMonoidHom.coprod_apply] using ZMod.lift_coe 2 ⟨zmultiplesHom G T, _⟩ 1
  have h₂ : f (0, 1) = Q := by
    simpa [f, AddMonoidHom.coprod_apply] using ZMod.lift_coe 4 ⟨zmultiplesHom G Q, _⟩ 1
  refine ⟨f, (injective_iff_map_eq_zero f).mpr fun p hp ↦ ?_, h₁, h₂⟩
  -- `T + Q = 0` would give `2 • Q = -(2 • T) = 0`.
  have hTQ' : T + Q ≠ 0 := fun h ↦ hQ₂ (by
    rw [← neg_eq_of_add_eq_zero_right h, smul_neg, hT, neg_zero])
  have hQ' : (2 • Q : G) = -(2 • Q) := by
    rw [eq_neg_iff_add_eq_zero, ← add_nsmul, hQ]
  have hp' : ∀ p : ZMod 2 × ZMod 4, p = 0 ∨ p = (1, 0) ∨ p = (0, 1) ∨ p = 2 • (0, 1) ∨
      p = -(0, 1) ∨ p = (1, 0) + (0, 1) ∨ p = (1, 0) + 2 • (0, 1) ∨ p = (1, 0) - (0, 1) := by
    decide
  rcases hp' p with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [map_add, map_sub, map_nsmul, map_neg, h₁, h₂, neg_eq_zero] at hp ⊢
  · exact absurd hp hT₀
  · exact absurd hp (fun h ↦ hQ₂ (by rw [h, smul_zero]))
  · exact absurd hp hQ₂
  · exact absurd hp (fun h ↦ hQ₂ (by rw [h, smul_zero]))
  · exact absurd hp hTQ'
  · exact absurd (eq_neg_of_add_eq_zero_left hp) (by rwa [← hQ'])
  · exact absurd hp (fun h ↦ hQ₂ (by rw [← sub_eq_zero.mp h, hT]))

end TauCeti
