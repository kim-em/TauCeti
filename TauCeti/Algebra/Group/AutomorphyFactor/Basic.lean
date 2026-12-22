/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Pi.Lemmas
public import Mathlib.Algebra.Module.Equiv.Defs
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.Submodule.Defs
import scripts.DocRoles

set_option doc.verso true

/-!
# Automorphy factors

Let a monoid $`G` act on the left on a set $`X`, and let $`H` be a monoid. An _automorphy factor_
$`J : \operatorname{AutomorphyFactor}(G, X, H)` is a function $`J : G \to X \to H` with

* $`J(1, x) = 1` (normalization), and
* $`J(g \cdot h, x) = J(g, h \cdot x) \cdot J(h, x)` (the cocycle law, with the base point shifted
  to $`h \cdot x` in the first factor).

When $`H` acts on a coefficient $`V`, a _section_ of $`J` is a function $`f : X \to V` with the
transformation law $`f (g \cdot x) = J g x \cdot f x`; the cocycle law is exactly what applying this
law twice requires. The typical coefficient group is $`H`, the group of $`R`-linear automorphisms of
$`V`, acting on $`V` by evaluation, whose product is composition, so that the cocycle law reads
$`J(g \cdot h, x) = J(g, h \cdot x) \circ J(h, x)`. The scalar factors of classical modular forms
take values in $`H = \mathbb{C}^x` acting on $`V = \mathbb{C}`, for example
$`J g \tau = (c \tau + d)^k` for $`g = [a, b; c, d]` in $`\operatorname{SL}(2, \mathbb{Z})` acting
on the upper half-plane.

A frame change by $`u : X \to H` replaces $`J` by
$`J'(g, x) = u(g \cdot x) \cdot J(g, x) \cdot u(x)^{-1}`
({forward (full := TauCeti.AutomorphicBundles.AutomorphyFactor.changeFrame)}`AutomorphyFactor.changeFrame`).
It is an action of the group $`X \to H` on automorphy factors, and
$`f \mapsto (x \mapsto u x \cdot f x)` identifies the sections of $`J` with those of $`J'`
({forward (full := TauCeti.AutomorphicBundles.AutomorphyFactor.changeFrameSectionsEquiv)}`AutomorphyFactor.changeFrameSectionsEquiv`).
Factors with values in a commutative monoid (respectively group) form a commutative monoid
(respectively group) under pointwise multiplication; for scalar factors this is the addition of
weights.

Conversely, a scalar transformation law detects the cocycle law at every point where the section
does not vanish ({forward}`TauCeti.AutomorphicBundles.cocycle_at_of_automorphy_of_ne_zero`), so a
nowhere vanishing scalar section determines an automorphy factor
({forward (full := TauCeti.AutomorphicBundles.AutomorphyFactor.ofNeZero)}`AutomorphyFactor.ofNeZero`).
At a zero of the section nothing can be deduced: the zero function satisfies the transformation law
for every function $`J`.

## Main declarations

* {forward}`TauCeti.AutomorphicBundles.AutomorphyFactor`: normalized functional automorphy factors.
* {forward}`TauCeti.AutomorphicBundles.AutomorphyFactor.sections`: the module of sections of a
  factor.
* {forward}`TauCeti.AutomorphicBundles.AutomorphyFactor.changeFrame`: gauge change by a frame
  $`u : X \to H`.
* {forward}`TauCeti.AutomorphicBundles.AutomorphyFactor.changeFrameSectionsEquiv`: the induced
  isomorphism of section modules.
* {forward}`TauCeti.AutomorphicBundles.AutomorphyFactor.map_mul_inv_rev`: the cocycle law of the
  right base action $`x \mapsto g^{-1} \cdot x`.
* {forward}`TauCeti.AutomorphicBundles.cocycle_at_of_automorphy_of_ne_zero`: a scalar transformation
  law forces the cocycle law where the section is nonzero.

## References

* Kai-Wen Lan, _An example-based introduction to Shimura varieties_, §4.2.7, pp. 49–50. The scalar
  cocycle printed on p. 49 omits the shift of the base point in its first factor; the law here is
  the one forced by the transformation law, and agrees with Mathlib's
  {name (scope := "Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction")}`UpperHalfPlane.denom_cocycle`.
* J. S. Milne, _Canonical models of (mixed) Shimura varieties and automorphic vector bundles_,
  in _Automorphic forms, Shimura varieties, and L-functions I_, 1990, III §2.
-/

public section

namespace TauCeti.AutomorphicBundles

/-- A normalized automorphy factor for a left action of {lean}`G` on {lean}`X` with values in a
monoid {lean}`H`: a function $`J : G \to X \to H` with $`J(1, x) = 1` and
$`J(g \cdot h, x) = J(g, h \cdot x) \cdot J(h, x)`. -/
structure AutomorphyFactor (G X H : Type*) [Monoid G] [MulAction G X] [Monoid H] where
  /-- The value $`J(g, x)` of the factor at $`g : G` and $`x : X`. -/
  toFun : G → X → H
  map_one' : ∀ x, toFun 1 x = 1
  map_mul' : ∀ g h x, toFun (g * h) x = toFun g (h • x) * toFun h x

namespace AutomorphyFactor

section Monoid

variable {G X H : Type*} [Monoid G] [MulAction G X] [Monoid H]

instance : FunLike (AutomorphyFactor G X H) G (X → H) where
  coe := toFun
  coe_injective J J' h := by cases J; cases J'; congr

@[simp]
theorem toFun_eq_coe (J : AutomorphyFactor G X H) : J.toFun = ⇑J := rfl

@[simp]
theorem coe_mk (f : G → X → H) (h₁ h₂) : ⇑(⟨f, h₁, h₂⟩ : AutomorphyFactor G X H) = f := rfl

/-- Two automorphy factors with the same value at every $`g` and $`x` are equal. -/
@[ext]
theorem ext {J J' : AutomorphyFactor G X H} (h : ∀ g x, J g x = J' g x) : J = J' :=
  DFunLike.coe_injective <| funext fun g ↦ funext (h g)

@[simp]
protected theorem map_one (J : AutomorphyFactor G X H) (x : X) : J 1 x = 1 :=
  J.map_one' x

@[simp]
protected theorem map_mul (J : AutomorphyFactor G X H) (g h : G) (x : X) :
    J (g * h) x = J g (h • x) * J h x :=
  J.map_mul' g h x

/-- A monoid homomorphism gives an automorphy factor independent of the base point. -/
def ofMonoidHom (ρ : G →* H) : AutomorphyFactor G X H where
  toFun g _ := ρ g
  map_one' _ := map_one ρ
  map_mul' g h _ := map_mul ρ g h

@[simp] theorem ofMonoidHom_apply (ρ : G →* H) (g : G) (x : X) :
    (ofMonoidHom ρ : AutomorphyFactor G X H) g x = ρ g := (rfl)

/-- The trivial automorphy factor, with every value $`1`. -/
instance : One (AutomorphyFactor G X H) :=
  ⟨⟨fun _ _ ↦ 1, fun _ ↦ rfl, fun _ _ _ ↦ (mul_one 1).symm⟩⟩

@[simp]
theorem one_apply (g : G) (x : X) : (1 : AutomorphyFactor G X H) g x = 1 := rfl

@[simp, norm_cast]
theorem coe_one : ⇑(1 : AutomorphyFactor G X H) = 1 := rfl

instance : Inhabited (AutomorphyFactor G X H) := ⟨1⟩

end Monoid

/-! ### The right base action -/

section InverseBase

variable {G X H : Type*} [Group G] [MulAction G X] [Monoid H]

/-- The cocycle law of the right base action $`x \mapsto g^{-1} \cdot x`: the right factor
$`(x, g) \mapsto J g^{-1} x` satisfies {lean}`J (g * h)⁻¹ x = J h⁻¹ (g⁻¹ • x) * J g⁻¹ x`. -/
theorem map_mul_inv_rev (J : AutomorphyFactor G X H) (g h : G) (x : X) :
    J (g * h)⁻¹ x = J h⁻¹ (g⁻¹ • x) * J g⁻¹ x := by
  rw [mul_inv_rev, AutomorphyFactor.map_mul]

end InverseBase

section GroupValued

variable {G X H : Type*} [Group G] [MulAction G X] [DivisionMonoid H]

/-- The value of an automorphy factor at $`g^{-1}` and the translated point $`g \cdot x` is the
inverse of its value at {lean}`g` and {lean}`x`. -/
@[simp]
theorem map_inv_smul (J : AutomorphyFactor G X H) (g : G) (x : X) :
    J g⁻¹ (g • x) = (J g x)⁻¹ := by
  apply (DivisionMonoid.inv_eq_of_mul (J g x) _ ?_).symm
  simpa only [mul_inv_cancel, AutomorphyFactor.map_one, inv_smul_smul] using
    (J.map_mul g g⁻¹ (g • x)).symm

end GroupValued

/-! ### Pointwise products -/

section Commutative

variable {G X H : Type*} [Monoid G] [MulAction G X]

section CommMonoid

variable [CommMonoid H]

instance : Mul (AutomorphyFactor G X H) where
  mul J J' := ⟨fun g x ↦ J g x * J' g x, fun x ↦ by simp, fun g h x ↦ by
    simp only [AutomorphyFactor.map_mul]; exact mul_mul_mul_comm _ _ _ _⟩

@[simp]
theorem mul_apply (J J' : AutomorphyFactor G X H) (g : G) (x : X) :
    (J * J') g x = J g x * J' g x := rfl

@[simp, norm_cast]
theorem coe_mul (J J' : AutomorphyFactor G X H) : ⇑(J * J') = ⇑J * ⇑J' := rfl

instance : Pow (AutomorphyFactor G X H) ℕ where
  pow J n := ⟨fun g x ↦ J g x ^ n, fun x ↦ by simp, fun g h x ↦ by simp [mul_pow]⟩

@[simp]
theorem pow_apply (J : AutomorphyFactor G X H) (n : ℕ) (g : G) (x : X) :
    (J ^ n) g x = J g x ^ n := rfl

@[simp, norm_cast]
theorem coe_pow (J : AutomorphyFactor G X H) (n : ℕ) : ⇑(J ^ n) = ⇑J ^ n := rfl

/-- Automorphy factors with values in a commutative monoid form a commutative monoid under
pointwise multiplication. -/
instance : CommMonoid (AutomorphyFactor G X H) :=
  DFunLike.coe_injective.commMonoid _ coe_one coe_mul coe_pow

end CommMonoid

section CommGroup

variable [CommGroup H]

instance : Inv (AutomorphyFactor G X H) where
  inv J := ⟨fun g x ↦ (J g x)⁻¹, fun x ↦ by simp, fun g h x ↦ by simp [mul_comm]⟩

@[simp]
theorem inv_apply (J : AutomorphyFactor G X H) (g : G) (x : X) : J⁻¹ g x = (J g x)⁻¹ := rfl

@[simp, norm_cast]
theorem coe_inv (J : AutomorphyFactor G X H) : ⇑J⁻¹ = (⇑J)⁻¹ := rfl

instance : Div (AutomorphyFactor G X H) where
  div J J' := ⟨fun g x ↦ J g x / J' g x, fun x ↦ by simp, fun g h x ↦ by
    simp only [AutomorphyFactor.map_mul]; exact mul_div_mul_comm _ _ _ _⟩

@[simp]
theorem div_apply (J J' : AutomorphyFactor G X H) (g : G) (x : X) :
    (J / J') g x = J g x / J' g x := rfl

@[simp, norm_cast]
theorem coe_div (J J' : AutomorphyFactor G X H) : ⇑(J / J') = ⇑J / ⇑J' := rfl

instance : Pow (AutomorphyFactor G X H) ℤ where
  pow J n := ⟨fun g x ↦ J g x ^ n, fun x ↦ by simp, fun g h x ↦ by simp [mul_zpow]⟩

@[simp]
theorem zpow_apply (J : AutomorphyFactor G X H) (n : ℤ) (g : G) (x : X) :
    (J ^ n) g x = J g x ^ n := rfl

@[simp, norm_cast]
theorem coe_zpow (J : AutomorphyFactor G X H) (n : ℤ) : ⇑(J ^ n) = ⇑J ^ n := rfl

/-- Automorphy factors with values in a commutative group form a commutative group under pointwise
multiplication. -/
instance : CommGroup (AutomorphyFactor G X H) :=
  DFunLike.coe_injective.commGroup _ coe_one coe_mul coe_inv coe_div coe_pow coe_zpow

end CommGroup

end Commutative

/-! ### Change of frame -/

section ChangeFrame

variable {G X H : Type*} [Monoid G] [MulAction G X] [Group H]

/-- The automorphy factor $`J'(g, x) = u(g \cdot x) \cdot J(g, x) \cdot u(x)^{-1}` obtained from
{lean}`J` by the change of frame $`u : X \to H`. -/
def changeFrame (J : AutomorphyFactor G X H) (u : X → H) : AutomorphyFactor G X H where
  toFun g x := u (g • x) * J g x * (u x)⁻¹
  map_one' x := by simp
  map_mul' g h x := by simp [mul_smul, mul_assoc]

@[simp]
theorem changeFrame_apply (J : AutomorphyFactor G X H) (u : X → H) (g : G) (x : X) :
    J.changeFrame u g x = u (g • x) * J g x * (u x)⁻¹ := (rfl)

/-- Changing frame by the constant identity frame does nothing. -/
@[simp]
theorem changeFrame_one (J : AutomorphyFactor G X H) : J.changeFrame 1 = J := by
  ext; simp

/-- Changing frame first by {lean}`u` and then by {lean}`v` is changing frame by
{lean}`fun x => v x * u x`. -/
@[simp]
theorem changeFrame_changeFrame (J : AutomorphyFactor G X H) (u v : X → H) :
    (J.changeFrame u).changeFrame v = J.changeFrame (v * u) := by
  ext; simp [mul_assoc]

end ChangeFrame

/-! ### Sections -/

section Sections

variable {G X H : Type*} [Monoid G] [MulAction G X] [Monoid H]
  (R V : Type*) [Semiring R] [AddCommMonoid V] [Module R V] [DistribMulAction H V]
  [SMulCommClass H R V]

/-- The {lean}`R`-module of sections of an automorphy factor {lean}`J` with coefficients in
{lean}`V`: the functions $`f : X \to V` with $`f (g \cdot x) = J g x \cdot f x` for all $`g` and
$`x`. -/
def sections (J : AutomorphyFactor G X H) : Submodule R (X → V) where
  carrier := {f | ∀ g x, f (g • x) = J g x • f x}
  add_mem' hf hf' g x := by simp [hf g x, hf' g x, smul_add]
  zero_mem' g x := by simp
  smul_mem' r f hf g x := by simpa [hf g x] using (smul_comm (J g x) r (f x)).symm

variable {R V}

@[simp]
theorem mem_sections_iff {J : AutomorphyFactor G X H} {f : X → V} :
    f ∈ J.sections R V ↔ ∀ g x, f (g • x) = J g x • f x := Iff.rfl

/-- The sections of the trivial automorphy factor are the {lean}`G`-invariant functions. -/
theorem mem_sections_one_iff {f : X → V} :
    f ∈ (1 : AutomorphyFactor G X H).sections R V ↔ ∀ (g : G) x, f (g • x) = f x := by
  simp

end Sections

section SectionsChangeFrame

variable {G X H : Type*} [Monoid G] [MulAction G X] [Group H]
  {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V] [DistribMulAction H V]
  [SMulCommClass H R V]

/-- Multiplying a function by a frame {lean}`u` turns the sections of {lean}`J` exactly into the
sections of the frame change of {lean}`J` by {lean}`u`. -/
theorem smul_mem_sections_changeFrame_iff (J : AutomorphyFactor G X H) (u : X → H) {f : X → V} :
    (fun x ↦ u x • f x) ∈ (J.changeFrame u).sections R V ↔ f ∈ J.sections R V := by
  simp only [mem_sections_iff, changeFrame_apply, mul_smul, inv_smul_smul]
  exact forall₂_congr fun g x ↦ (MulAction.injective (u (g • x))).eq_iff

/-- The isomorphism $`f \mapsto (x \mapsto u x \cdot f x)` from the sections of {lean}`J` to the
sections of its frame change by {lean}`u`. -/
def changeFrameSectionsEquiv (J : AutomorphyFactor G X H) (u : X → H) :
    J.sections R V ≃ₗ[R] (J.changeFrame u).sections R V where
  toFun f := ⟨fun x ↦ u x • f.val x, (smul_mem_sections_changeFrame_iff J u).2 f.property⟩
  invFun f := ⟨fun x ↦ (u x)⁻¹ • f.val x, (smul_mem_sections_changeFrame_iff J u).1 <| by
    simpa only [smul_inv_smul] using f.property⟩
  map_add' f f' := by ext; simp [smul_add]
  map_smul' r f := by ext; exact smul_comm _ _ _
  left_inv f := by ext; simp
  right_inv f := by ext; simp

@[simp]
theorem changeFrameSectionsEquiv_apply (J : AutomorphyFactor G X H) (u : X → H)
    (f : J.sections R V) (x : X) :
    (changeFrameSectionsEquiv J u f : X → V) x = u x • (f : X → V) x := (rfl)

@[simp]
theorem changeFrameSectionsEquiv_symm_apply (J : AutomorphyFactor G X H) (u : X → H)
    (f : (J.changeFrame u).sections R V) (x : X) :
    ((changeFrameSectionsEquiv J u).symm f : X → V) x = (u x)⁻¹ • (f : X → V) x := (rfl)

end SectionsChangeFrame

end AutomorphyFactor

/-! ### Scalar sections detect the cocycle law -/

section Scalar

variable {G X K : Type*} [Monoid G] [MulAction G X] [MonoidWithZero K]

/-- If a scalar function {lean}`f` satisfies the transformation law
$`f(g \cdot x) = J(g, x) \cdot f(x)`, then {lean}`J` is normalized at every point where {lean}`f`
does not vanish. -/
theorem one_at_of_automorphy_of_ne_zero [IsRightCancelMulZero K] {J : G → X → K} {f : X → K}
    (hf : ∀ g x, f (g • x) = J g x * f x) {x : X} (hx : f x ≠ 0) : J 1 x = 1 := by
  refine mul_right_cancel₀ hx ?_
  rw [one_mul, ← hf, one_smul]

/-- If a scalar function {lean}`f` satisfies the transformation law {lean}`f (g • x) = J g x * f x`,
then {lean}`J` satisfies the shifted cocycle law at every point where {lean}`f` does not vanish. -/
theorem cocycle_at_of_automorphy_of_ne_zero [IsRightCancelMulZero K] {J : G → X → K} {f : X → K}
    (hf : ∀ g x, f (g • x) = J g x * f x) {x : X} (hx : f x ≠ 0) (g h : G) :
    J (g * h) x = J g (h • x) * J h x := by
  refine mul_right_cancel₀ hx ?_
  rw [← hf, mul_smul, hf, hf, mul_assoc]

/-- The automorphy factor determined by a nowhere vanishing scalar section {lean}`f` of a function
$`J : G \to X \to K`. -/
def AutomorphyFactor.ofNeZero [IsRightCancelMulZero K] (J : G → X → K) (f : X → K)
    (hf : ∀ g x, f (g • x) = J g x * f x) (hf₀ : ∀ x, f x ≠ 0) : AutomorphyFactor G X K where
  toFun := J
  map_one' x := one_at_of_automorphy_of_ne_zero hf (hf₀ x)
  map_mul' g h x := cocycle_at_of_automorphy_of_ne_zero hf (hf₀ x) g h

@[simp]
theorem AutomorphyFactor.coe_ofNeZero [IsRightCancelMulZero K] (J : G → X → K) (f : X → K)
    (hf : ∀ g x, f (g • x) = J g x * f x) (hf₀ : ∀ x, f x ≠ 0) :
    ⇑(AutomorphyFactor.ofNeZero J f hf hf₀) = J := (rfl)

end Scalar

end TauCeti.AutomorphicBundles
