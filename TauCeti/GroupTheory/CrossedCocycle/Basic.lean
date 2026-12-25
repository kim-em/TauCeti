/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.End
public import Mathlib.GroupTheory.GroupAction.Defs
import scripts.DocRoles

set_option doc.verso true

/-!
# Crossed cocycles and their gauge action

Let a monoid $`\Gamma` act on a group $`H` through a homomorphism $`\alpha` from $`\Gamma` to
{name}`MulAut` $`H`; $`H` need not be commutative. A *crossed cocycle* is a map $`c : \Gamma \to H`
with

$`c(\gamma \cdot \delta) = c(\gamma) \cdot \alpha(\gamma, c(\delta))`,

and *gauge* by $`h : H` is the map
$`(h \cdot c)(\gamma) = h \, c(\gamma) \, (\alpha(\gamma)(h))^{-1}`. Gauge is an action of $`H` on
crossed cocycles, and an $`\alpha`-equivariant homomorphism of coefficient groups sends crossed
cocycles to crossed cocycles compatibly with gauge. For trivial $`\alpha` crossed cocycles are
exactly the homomorphisms from $`\Gamma` to $`H`.

No topology is involved: the coefficient groups that occur are the groups of points $`H^\vee(B)` of
a group scheme on arbitrary coefficient algebras $`B`, and the action is part of the data of the
semidirect product, so it is given as a homomorphism to {name}`MulAut` $`H`.

Related files:

* {module -checked}`TauCeti.GroupTheory.CrossedCocycle.Splitting` identifies crossed cocycles for
  $`\beta \circ \eta`, where $`\eta` is a monoid homomorphism from $`\Gamma` to $`Q` and $`\beta` is
  a monoid homomorphism from $`Q` to {name}`MulAut` $`H`, with the homomorphisms from $`\Gamma` to
  the semidirect product $`H \rtimes_{\beta} Q` lifting $`\eta`, and, for $`\eta` the identity of a
  group, with the splittings of the semidirect product. This is the underlying algebraic
  correspondence by which a Langlands parameter from $`\Gamma` to $`H^\vee \rtimes \Gamma`
  projecting to the identity of $`\Gamma` is a crossed cocycle with values in the dual group
  $`H^\vee`.
* {module -checked}`TauCeti.GroupTheory.CrossedCocycle.NonabelianH1` identifies the continuous
  crossed cocycles, for topological groups and an action $`\alpha` agreeing with a
  {name}`MulDistribMulAction`, with the cocycles of
  {name (scope := "TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Basic")}`TauCeti.NonabelianH1`.
  When $`\Gamma` is discrete every crossed cocycle is continuous, so all crossed cocycles are
  cocycles of
  {name (scope := "TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Basic")}`TauCeti.NonabelianH1`.

## Main definitions

* {forward_lean}`TauCeti.CrossedCocycle α`: the crossed cocycles for the action $`\alpha` from
  $`\Gamma` to {name}`MulAut` $`H`.
* {forward}`TauCeti.CrossedCocycle.instMulAction`: the gauge action of $`H`.
* {forward}`TauCeti.CrossedCocycle.GaugeClass`: gauge orbits of crossed cocycles.
* {forward}`TauCeti.CrossedCocycle.comap`: restriction along a monoid homomorphism.
* {forward}`TauCeti.CrossedCocycle.map`: change of coefficients along an equivariant homomorphism.
* {forward}`TauCeti.CrossedCocycle.equivMonoidHom`: for the trivial action, crossed cocycles are
  homomorphisms.
* {forward}`TauCeti.CrossedCocycle.ofMonoidHom`: a homomorphism with values fixed by the action, as
  a crossed cocycle.
* {forward}`TauCeti.CrossedCocycle.conjInv`: the crossed cocycle $`\gamma \mapsto \gamma^{-1}` for
  conjugation.

## Main results

* {forward}`TauCeti.CrossedCocycle.action_apply_eq_pow_of_mul_eq_pow_mul`: the tame relation, for
  commutative values.
* {forward}`TauCeti.CrossedCocycle.map_smul`: change of coefficients commutes with gauge.
* {forward}`TauCeti.CrossedCocycle.map_id` and {forward}`TauCeti.CrossedCocycle.map_map`: change of
  coefficients is functorial.

## References

* J.-F. Dat, D. Helm, R. Kurinczuk, G. Moss, _Moduli of Langlands parameters_, §1.2 and §2.1.
* L. Fargues, P. Scholze, _Geometrization of the local Langlands correspondence_, §VIII.1.1.
* J.-P. Serre, _Galois Cohomology_, Springer, 1997, I.5.1.
-/

public section

namespace TauCeti

variable {Γ H : Type*} [Monoid Γ] [Group H]

/-- A *crossed cocycle* of {lean}`Γ` with values in {lean}`H` for the action
{lean}`α : Γ →* MulAut H`: a map $`c : \Gamma \to H` with
$`c(\gamma \cdot \delta) = c(\gamma) \cdot \alpha(\gamma, c(\delta))`. For trivial {lean}`α` these
are the homomorphisms {lean}`Γ →* H` ({forward}`TauCeti.CrossedCocycle.equivMonoidHom`). -/
structure CrossedCocycle (α : Γ →* MulAut H) where
  /-- The underlying map of a crossed cocycle. -/
  toFun : Γ → H
  /-- The crossed cocycle identity
  $`c(\gamma \cdot \delta) = c(\gamma) \cdot \alpha(\gamma, c(\delta))`. -/
  map_mul' : ∀ γ δ : Γ, toFun (γ * δ) = toFun γ * α γ (toFun δ)

namespace CrossedCocycle

variable {α : Γ →* MulAut H}

instance : FunLike (CrossedCocycle α) Γ H where
  coe := toFun
  coe_injective c c' h := by
    cases c
    cases c'
    congr

@[ext]
theorem ext {c c' : CrossedCocycle α} (h : ∀ γ, c γ = c' γ) : c = c' :=
  DFunLike.ext _ _ h

@[simp]
theorem coe_mk (f : Γ → H) (hf : ∀ γ δ : Γ, f (γ * δ) = f γ * α γ (f δ)) :
    ⇑(⟨f, hf⟩ : CrossedCocycle α) = f :=
  (rfl)

/-- The crossed cocycle identity. -/
theorem apply_mul (c : CrossedCocycle α) (γ δ : Γ) : c (γ * δ) = c γ * α γ (c δ) :=
  c.map_mul' γ δ

/-- A crossed cocycle takes the value $`1` at $`1`. -/
@[simp]
theorem apply_one (c : CrossedCocycle α) : c 1 = 1 := by
  simpa using c.apply_mul 1 1

/-- The value of a crossed cocycle at an inverse. -/
@[simp]
theorem apply_inv {Γ : Type*} [Group Γ] {α : Γ →* MulAut H} (c : CrossedCocycle α) (γ : Γ) :
    c γ⁻¹ = α γ⁻¹ (c γ)⁻¹ := by
  refine (mul_eq_one_iff_eq_inv.mp ?_).trans (map_inv (α γ⁻¹) (c γ)).symm
  simpa using (c.apply_mul γ⁻¹ γ).symm

/-- Two elements with the same action have the same value under a crossed cocycle exactly when the
value at their quotient is $`1`. -/
theorem apply_mul_inv_eq_one_iff {Γ : Type*} [Group Γ] {α : Γ →* MulAut H} (c : CrossedCocycle α)
    {γ δ : Γ} (h : α γ = α δ) : c (γ * δ⁻¹) = 1 ↔ c γ = c δ := by
  simp [c.apply_mul, h, mul_inv_eq_one]

/-- A crossed cocycle is multiplicative on the powers of an element that acts trivially. -/
theorem apply_pow_of_eq_one (c : CrossedCocycle α) {τ : Γ} (hτ : α τ = 1) (n : ℕ) :
    c (τ ^ n) = c τ ^ n := by
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ, c.apply_mul, ih, hτ]

/-- *The tame relation for commutative values.* Let $`F \cdot \tau = \tau^q \cdot F` and let
{lean}`τ` act trivially. Then the action of {lean}`F` on the value at {lean}`τ` is the {lean}`q`-th
power. For the trivial action this says that the value is killed by $`q - 1`, and for the inversion
that it is killed by $`q + 1`.
-/
theorem action_apply_eq_pow_of_mul_eq_pow_mul {H : Type*} [CommGroup H] {α : Γ →* MulAut H}
    (c : CrossedCocycle α) {F τ : Γ} {q : ℕ} (h : F * τ = τ ^ q * F) (hτ : α τ = 1) :
    α F (c τ) = c τ ^ q := by
  have h1 := congrArg c h
  simpa [c.apply_mul, c.apply_pow_of_eq_one hτ, hτ, mul_comm (c F)] using h1

/-- The unit crossed cocycle $`\gamma \mapsto 1`. -/
instance : One (CrossedCocycle α) :=
  ⟨⟨fun _ ↦ 1, fun γ _ ↦ by simp⟩⟩

@[simp]
theorem one_apply (γ : Γ) : (1 : CrossedCocycle α) γ = 1 :=
  (rfl)

instance : Inhabited (CrossedCocycle α) :=
  ⟨1⟩

/-- With trivial coefficients, the unit crossed cocycle is the only one. -/
instance [Subsingleton H] : Subsingleton (CrossedCocycle α) :=
  ⟨fun _ _ ↦ ext fun _ ↦ Subsingleton.elim _ _⟩

/-! ### The gauge action -/

/-- *Gauge* by $`h : H` sends a crossed cocycle $`c` to
$`\gamma \mapsto h \, c(\gamma) \, (\alpha(\gamma)(h))^{-1}`. -/
instance : SMul H (CrossedCocycle α) where
  smul h c :=
    { toFun γ := h * c γ * (α γ h)⁻¹
      map_mul' γ δ := by
        simp [c.apply_mul, mul_assoc] }

@[simp]
theorem smul_apply (h : H) (c : CrossedCocycle α) (γ : Γ) :
    (h • c) γ = h * c γ * (α γ h)⁻¹ :=
  (rfl)

/-- Gauge is an action of {lean}`H` on crossed cocycles. -/
instance instMulAction : MulAction H (CrossedCocycle α) where
  one_smul c := ext fun γ ↦ by simp
  mul_smul h k c := ext fun γ ↦ by simp [mul_assoc]

/-- Algebraic nonabelian first cohomology, the set of gauge orbits of crossed cocycles. -/
abbrev GaugeClass (α : Γ →* MulAut H) : Type _ :=
  MulAction.orbitRel.Quotient H (CrossedCocycle α)

/-! ### Change of coefficients -/

section Map

variable {H' H'' : Type*} [Group H'] [Group H''] {α' : Γ →* MulAut H'} {α'' : Γ →* MulAut H''}

/-- An {lean}`α`-equivariant homomorphism {lean}`f : H →* H'` sends crossed cocycles to crossed
cocycles, by $`c \mapsto f \circ c`. -/
def map (f : H →* H') (hf : ∀ γ x, f (α γ x) = α' γ (f x)) (c : CrossedCocycle α) :
    CrossedCocycle α' where
  toFun γ := f (c γ)
  map_mul' γ δ := by rw [c.apply_mul, map_mul, hf]

@[simp]
theorem map_apply (f : H →* H') (hf : ∀ γ x, f (α γ x) = α' γ (f x)) (c : CrossedCocycle α)
    (γ : Γ) : c.map f hf γ = f (c γ) :=
  (rfl)

/-- Change of coefficients along the identity does nothing. -/
@[simp]
theorem map_id (c : CrossedCocycle α) : c.map (MonoidHom.id H) (fun _ _ ↦ rfl) = c :=
  ext fun _ ↦ by simp

/-- Successive changes of coefficients agree with the change along the composite. -/
@[simp]
theorem map_map (f : H →* H') (hf : ∀ γ x, f (α γ x) = α' γ (f x)) (g : H' →* H'')
    (hg : ∀ γ x, g (α' γ x) = α'' γ (g x)) (c : CrossedCocycle α) :
    (c.map f hf).map g hg = c.map (g.comp f) (fun γ x ↦ by simp [hf, hg]) :=
  ext fun _ ↦ by simp

@[simp]
theorem map_one (f : H →* H') (hf : ∀ γ x, f (α γ x) = α' γ (f x)) :
    (1 : CrossedCocycle α).map f hf = 1 :=
  ext fun _ ↦ by simp

/-- Change of coefficients commutes with gauge. -/
@[simp]
theorem map_smul (f : H →* H') (hf : ∀ γ x, f (α γ x) = α' γ (f x)) (h : H)
    (c : CrossedCocycle α) : (h • c).map f hf = f h • c.map f hf :=
  ext fun _ ↦ by simp [hf]

end Map

/-! ### Restriction -/

section Restriction

variable {Δ Θ : Type*} [Monoid Δ] [Monoid Θ]

/-- Restriction along {lean}`f` gives a crossed cocycle for the pulled-back action. -/
def comap (c : CrossedCocycle α) (f : Δ →* Γ) : CrossedCocycle (α.comp f) where
  toFun δ := c (f δ)
  map_mul' δ ε := by simpa only [map_mul, MonoidHom.comp_apply] using c.apply_mul (f δ) (f ε)

@[simp]
theorem comap_apply (c : CrossedCocycle α) (f : Δ →* Γ) (δ : Δ) :
    c.comap f δ = c (f δ) :=
  (rfl)

@[simp]
theorem comap_id (c : CrossedCocycle α) : c.comap (MonoidHom.id Γ) = c :=
  ext fun _ ↦ rfl

@[simp]
theorem comap_comap (c : CrossedCocycle α) (f : Δ →* Γ) (g : Θ →* Δ) :
    (c.comap f).comap g = c.comap (f.comp g) :=
  ext fun δ ↦ by simp

@[simp]
theorem one_comap (f : Δ →* Γ) : (1 : CrossedCocycle α).comap f = 1 :=
  ext fun δ ↦ by simp

@[simp]
theorem comap_one (c : CrossedCocycle α) : c.comap (1 : Δ →* Γ) = 1 :=
  ext fun δ ↦ by simp

@[simp]
theorem comap_smul (c : CrossedCocycle α) (f : Δ →* Γ) (h : H) :
    (h • c).comap f = h • c.comap f :=
  ext fun δ ↦ by simp

/-- Restriction along a surjective homomorphism is injective. -/
theorem comap_injective {f : Δ →* Γ} (hf : Function.Surjective f) :
    Function.Injective fun c : CrossedCocycle α ↦ c.comap f :=
  fun c c' h ↦ ext fun γ ↦ by
    obtain ⟨δ, rfl⟩ := hf γ
    simpa using congr($h δ)

/-- Restriction commutes with equivariant change of coefficients. -/
@[simp]
theorem comap_map {K : Type*} [Group K] {β : Γ →* MulAut K} (c : CrossedCocycle α)
    (f : Δ →* Γ) (u : H →* K) (hu : ∀ γ x, u (α γ x) = β γ (u x)) :
    (c.map u hu).comap f = (c.comap f).map u (fun δ x ↦ hu (f δ) x) :=
  ext fun δ ↦ by simp

end Restriction

/-! ### Trivial action -/

/-- For the trivial action, crossed cocycles are exactly the homomorphisms {lean}`Γ →* H`. -/
def equivMonoidHom : CrossedCocycle (1 : Γ →* MulAut H) ≃ (Γ →* H) where
  toFun c :=
    { toFun := c
      map_one' := c.apply_one
      map_mul' γ δ := by rw [c.apply_mul, MonoidHom.one_apply, MulAut.one_apply] }
  invFun f := ⟨f, fun γ δ ↦ by rw [map_mul, MonoidHom.one_apply, MulAut.one_apply]⟩
  left_inv c := ext fun _ ↦ by simp only [coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  right_inv f := MonoidHom.ext fun _ ↦ by simp only [coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]

@[simp]
theorem equivMonoidHom_apply (c : CrossedCocycle (1 : Γ →* MulAut H)) (γ : Γ) :
    equivMonoidHom c γ = c γ :=
  (rfl)

@[simp]
theorem equivMonoidHom_symm_apply (f : Γ →* H) (γ : Γ) : equivMonoidHom.symm f γ = f γ :=
  (rfl)

/-! ### Homomorphisms with fixed values -/

/-- A homomorphism {lean}`c : Γ →* H` whose values are fixed by the action {lean}`α` is a crossed
cocycle for {lean}`α`. -/
def ofMonoidHom (c : Γ →* H) (hc : ∀ γ δ, α γ (c δ) = c δ) : CrossedCocycle α where
  toFun := c
  map_mul' γ δ := by rw [map_mul, hc]

@[simp]
theorem ofMonoidHom_apply (c : Γ →* H) (hc : ∀ γ δ, α γ (c δ) = c δ) (γ : Γ) :
    ofMonoidHom c hc γ = c γ :=
  (rfl)

/-- For the trivial action, {name}`TauCeti.CrossedCocycle.ofMonoidHom` is the inverse of
{name}`TauCeti.CrossedCocycle.equivMonoidHom`. -/
theorem ofMonoidHom_eq_equivMonoidHom_symm (c : Γ →* H)
    (hc : ∀ γ δ, (1 : Γ →* MulAut H) γ (c δ) = c δ) :
    ofMonoidHom c hc = equivMonoidHom.symm c :=
  ext fun _ ↦ by simp

/-! ### The conjugation action -/

/-- A group acting on itself by conjugation has the crossed cocycle $`\gamma \mapsto \gamma^{-1}`.
-/
def conjInv (G : Type*) [Group G] : CrossedCocycle (MulAut.conj : G →* MulAut G) where
  toFun γ := γ⁻¹
  map_mul' γ δ := by simp [mul_assoc]

@[simp]
theorem conjInv_apply {G : Type*} [Group G] (γ : G) : conjInv G γ = γ⁻¹ :=
  (rfl)

end CrossedCocycle

end TauCeti
