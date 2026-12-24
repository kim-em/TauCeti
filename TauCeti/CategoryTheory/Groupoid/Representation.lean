/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Action
public import Mathlib.Data.Bundle
public import Mathlib.RepresentationTheory.Invariants
public import TauCeti.CategoryTheory.Groupoid.Action
import scripts.DocRoles

set_option doc.verso true

/-!
# Linear representations of groupoids on families of modules

A *representation* of a groupoid $`C` on a family $`V` of $`R`-modules indexed by its objects
({forward}`TauCeti.GroupoidRepresentation` applied to $`R`, $`C` and $`V`) lets each arrow
$`f : m \longrightarrow n` act by an $`R`-linear map $`V m \to V n`, the identities acting by the
identity and composites by composites. When $`V` is a vector bundle over the objects of a Lie
groupoid, this is the algebraic part of a vector bundle with an action of the arrows: on a proper
étale presentation of an orbifold it is the data of a vector orbibundle, whose smoothness is the
subject of {module -checked}`TauCeti.Geometry.Manifold.Groupoid.Representation`. The fibres are
those of the given family $`V`, so a representation is data over $`V`, rather than a functor to
modules with arbitrary values on objects.

A representation acts on the total space {forward_lean}`Bundle.TotalSpace F V` along its projection
({forward}`TauCeti.GroupoidRepresentation.toGroupoidAction`): the arrow $`f : m \longrightarrow n`
sends $`(m, v)` to $`(n, f \cdot v)`. In a groupoid every arrow acts by a linear equivalence
({forward}`TauCeti.GroupoidRepresentation.linearEquiv`), with inverse the action of the inverse
arrow.

The *invariant sections* ({forward}`TauCeti.GroupoidRepresentation.invariants`) are the families
$`s m \in V m` with $`f \cdot s m = s n` for every arrow $`f : m \longrightarrow n`. They form a
submodule of the sections, and the value of an invariant section at $`m` is fixed by the
automorphism group of $`m`, which acts on $`V(m)` through the representation
{forward}`TauCeti.GroupoidRepresentation.autRepresentation` at $`m`. So an invariant section
vanishes wherever this isotropy representation has no nonzero fixed vector
({forward}`TauCeti.GroupoidRepresentation.apply_eq_zero_of_mem_invariants`), even though the family
$`V` itself may be trivial.

For the action category $`G \ltimes Y` of a monoid action, a representation $`\sigma` of $`G` on a
module $`W` gives a representation of $`G \ltimes Y` on the trivial family with fibre $`W`
({forward}`TauCeti.GroupoidRepresentation.ofRepresentation`), the arrow labelled $`g` acting by
$`\sigma g`. Its invariant sections are the maps $`s : Y \to W` with
$`s(g \cdot y) = \sigma(g)(s(y))`
({forward}`TauCeti.GroupoidRepresentation.mem_invariants_ofRepresentation_iff`). Over the point with
the action of $`\mathbb{Z}^x`, the global quotient $`[\cdot/(\mathbb{Z}/2)]`, the sign
representation on $`R` is a representation of a trivial family with no nonzero invariant section
({forward}`TauCeti.GroupoidRepresentation.invariants_ofRepresentation_sign_eq_bot`): its invariant
sections contain no frame, although the constant section $`1` frames the family.

## Main definitions

* {forward}`TauCeti.GroupoidRepresentation` applied to $`R`, $`C` and $`V`: a representation of $`C`
  on the family $`V`.
* {forward}`TauCeti.GroupoidRepresentation.toGroupoidAction`: its action on the total space.
* {forward}`TauCeti.GroupoidRepresentation.linearEquiv`: the linear equivalence by which an arrow of
  a groupoid acts.
* {forward}`TauCeti.GroupoidRepresentation.autRepresentation`: the representation of the
  automorphism group of an object on its fibre.
* {forward}`TauCeti.GroupoidRepresentation.invariants`: the submodule of invariant sections.
* {forward}`TauCeti.GroupoidRepresentation.ofRepresentation`: the representation of an action
  category given by a representation of the acting monoid.

## References

* I. Moerdijk and J. Mrčun, _Introduction to foliations and Lie groupoids_, Cambridge Stud. Adv.
  Math. 91, Cambridge University Press (2003), Section 5.3 (representations of groupoids).
* A. Adem, J. Leida and Y. Ruan, _Orbifolds and stringy topology_, Cambridge Tracts in Math. 171,
  Cambridge University Press (2007), Section 2.1 (orbifold vector bundles).
-/

public section

open CategoryTheory Bundle

namespace TauCeti

/-- A *representation* of the category {lean}`C`, typically a groupoid, on a family {lean}`V` of
{lean}`R`-modules indexed by its objects: each arrow $`f : m \longrightarrow n` acts by an
{lean}`R`-linear map $`V m \to V n`, the identity arrows by the identity maps, and composites of
arrows by composites of the maps. -/
structure GroupoidRepresentation (R : Type*) [Semiring R] (C : Type*) [Category C]
    (V : C → Type*) [∀ m, AddCommMonoid (V m)] [∀ m, Module R (V m)] where
  /-- The linear map {lean}`V m → V n` by which an arrow $`m \longrightarrow n` acts. -/
  map {m n : C} : (m ⟶ n) → V m →ₗ[R] V n
  /-- The identity arrow of {lean}`m` acts by the identity of {lean}`V m`. -/
  map_id (m : C) : map (𝟙 m) = LinearMap.id
  /-- The composite $`f \gg g` acts by the action of {lean}`f` followed by the action of {lean}`g`.
-/
  map_comp {m n k : C} (f : m ⟶ n) (g : n ⟶ k) : map (f ≫ g) = map g ∘ₗ map f

namespace GroupoidRepresentation

attribute [simp] map_id

section Semiring

variable {R : Type*} [Semiring R] {C : Type*} [Category C] {V : C → Type*}
  [∀ m, AddCommMonoid (V m)] [∀ m, Module R (V m)] (ρ : GroupoidRepresentation R C V)

/-- Two representations on the same family are equal when every arrow acts by the same map. -/
@[ext]
theorem ext {ρ ρ' : GroupoidRepresentation R C V}
    (h : ∀ ⦃m n : C⦄ (f : m ⟶ n), ρ.map f = ρ'.map f) : ρ = ρ' := by
  have key : (fun m n (f : m ⟶ n) ↦ ρ.map f) = fun m n f ↦ ρ'.map f := by
    funext m n f
    exact h f
  cases ρ
  cases ρ'
  simp only [mk.injEq]
  exact key

/-- A composite of arrows acts on a vector by the action of the first arrow followed by the
action of the second. -/
@[simp]
theorem map_comp_apply {m n k : C} (f : m ⟶ n) (g : n ⟶ k) (v : V m) :
    ρ.map (f ≫ g) v = ρ.map g (ρ.map f v) := by
  rw [ρ.map_comp, LinearMap.comp_apply]

/-! ### The action on the total space -/

variable (F : Type*)

/-- *The action of a representation on the total space.* The arrow $`f : m \longrightarrow n` sends
the point $`(m, v)` of the total space {lean}`Bundle.TotalSpace F V` to $`(n, f \cdot v)`; this is
an action of {lean}`C` along the projection to the objects. -/
@[implicit_reducible]
def toGroupoidAction : GroupoidAction C (TotalSpace.proj : TotalSpace F V → C) where
  act a x h := ⟨a.right, ρ.map (eqToHom h.symm ≫ a.hom) x.snd⟩
  p_act _ _ _ := rfl
  act_unit x := by simp
  act_comp a b x ha hab := by
    obtain ⟨m, v⟩ := x
    obtain ⟨a₁, a₂, f⟩ := a
    obtain ⟨b₁, b₂, g⟩ := b
    dsimp only at ha hab
    subst ha hab
    -- The composite total arrow is `⟨a₁, b₂, f ≫ g⟩`, whose definition is not exposed.
    have key (c : Quiver.Total C) (hc : c = ⟨a₁, b₂, f ≫ g⟩) (h : c.left = a₁) :
        TotalSpace.mk' F c.right (ρ.map (eqToHom h.symm ≫ c.hom) v) =
          TotalSpace.mk' F b₂ (ρ.map g (ρ.map f v)) := by
      subst hc
      simp
    refine (key _ (Quiver.Total.mk_comp_mk f g) (Quiver.Total.comp_left _ _ rfl)).trans ?_
    simp

/-- The action of a total arrow {lean}`a` on a point {lean}`x` over its source: the arrow, moved to
start at the base point of {lean}`x`, acts on the vector of {lean}`x`. -/
theorem act_toGroupoidAction (a : Quiver.Total C) (x : TotalSpace F V) (h : a.left = x.proj) :
    (ρ.toGroupoidAction F).act a x h =
      TotalSpace.mk' F a.right (ρ.map (eqToHom h.symm ≫ a.hom) x.snd) :=
  (rfl)

/-- An arrow $`f : m \longrightarrow n` acts on the point $`(m, v)` of the total space as
$`(n, f \cdot v)`. -/
@[simp]
theorem act_toGroupoidAction_mk {m n : C} (f : m ⟶ n) (v : V m) :
    (ρ.toGroupoidAction F).act ⟨m, n, f⟩ (TotalSpace.mk' F m v) rfl =
      TotalSpace.mk' F n (ρ.map f v) := by
  simp [act_toGroupoidAction]

/-! ### Arrows of a groupoid act by linear equivalences -/

section IsGroupoid

variable [IsGroupoid C]

/-- In a groupoid every arrow $`f : m \longrightarrow n` acts by a linear equivalence
{lean}`V m ≃ V n`, whose inverse is the action of the inverse arrow. -/
noncomputable def linearEquiv {m n : C} (f : m ⟶ n) : V m ≃ₗ[R] V n :=
  LinearEquiv.ofLinearMap (ρ.map f) (ρ.map (inv f))
    (by rw [← ρ.map_comp, IsIso.inv_hom_id, ρ.map_id])
    (by rw [← ρ.map_comp, IsIso.hom_inv_id, ρ.map_id])

@[simp]
theorem coe_linearEquiv {m n : C} (f : m ⟶ n) : ⇑(ρ.linearEquiv f) = ρ.map f :=
  (rfl)

@[simp]
theorem linearEquiv_symm_apply {m n : C} (f : m ⟶ n) (v : V n) :
    (ρ.linearEquiv f).symm v = ρ.map (inv f) v :=
  (rfl)

end IsGroupoid

/-! ### Invariant sections -/

/-- The *invariant sections* of a representation: the families $`s m \in V m` with
$`f \cdot s m = s n` for every arrow $`f : m \longrightarrow n`. -/
def invariants : Submodule R (Π m, V m) where
  carrier := {s | ∀ ⦃m n : C⦄ (f : m ⟶ n), ρ.map f (s m) = s n}
  add_mem' hs ht _ _ f := by simp [hs f, ht f]
  zero_mem' _ _ _ := map_zero _
  smul_mem' c _ hs _ _ f := by simp [hs f]

@[simp]
theorem mem_invariants {s : Π m, V m} :
    s ∈ ρ.invariants ↔ ∀ ⦃m n : C⦄ (f : m ⟶ n), ρ.map f (s m) = s n :=
  Iff.rfl

end Semiring

section CommSemiring

variable {R : Type*} [CommSemiring R] {C : Type*} [Category C] {V : C → Type*}
  [∀ m, AddCommMonoid (V m)] [∀ m, Module R (V m)] (ρ : GroupoidRepresentation R C V)

/-- The *isotropy representation* at an object {lean}`m`: the automorphism group of {lean}`m` acts
on the fibre {lean}`V m`. -/
def autRepresentation (m : C) : Representation R (Aut m) (V m) where
  toFun e := ρ.map e.asIso.hom
  map_one' := by simp [Module.End.one_eq_id]
  map_mul' e e' := by simp [ρ.map_comp, Module.End.mul_eq_comp]

@[simp]
theorem autRepresentation_apply (m : C) (e : Aut m) : ρ.autRepresentation m e = ρ.map e.asIso.hom :=
  (rfl)

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R] {C : Type*} [Category C] {V : C → Type*}
  [∀ m, AddCommGroup (V m)] [∀ m, Module R (V m)] (ρ : GroupoidRepresentation R C V)

/-- The value of an invariant section at an object is fixed by its isotropy representation. -/
theorem apply_mem_invariants_autRepresentation {s : Π m, V m} (hs : s ∈ ρ.invariants) (m : C) :
    s m ∈ (ρ.autRepresentation m).invariants := fun e ↦ hs e.asIso.hom

/-- An invariant section vanishes at every object whose isotropy representation has no nonzero
fixed vector. -/
theorem apply_eq_zero_of_mem_invariants {s : Π m, V m} (hs : s ∈ ρ.invariants) {m : C}
    (hm : (ρ.autRepresentation m).invariants = ⊥) : s m = 0 := by
  simpa [hm] using ρ.apply_mem_invariants_autRepresentation hs m

end CommRing

/-! ### Representations of action categories -/

section ActionCategory

variable {R : Type*} [CommSemiring R] {G Y W : Type*} [Monoid G] [MulAction G Y]
  [AddCommMonoid W] [Module R W]

/-- *The representation of an action category given by a representation of the monoid.* For a
representation {lean}`σ` of {lean}`G` on {lean}`W`, the action category $`G \ltimes Y` acts on the
trivial family with fibre {lean}`W`, the arrow labelled $`g` by $`\sigma g`. -/
def ofRepresentation (σ : Representation R G W) :
    GroupoidRepresentation R (ActionCategory G Y) (Trivial (ActionCategory G Y) W) where
  map f := σ f.hom
  map_id m := by simp [ActionCategory.id_hom, Module.End.one_eq_id]
  map_comp f g := by simp [ActionCategory.comp_hom, Module.End.mul_eq_comp]

@[simp]
theorem ofRepresentation_map (σ : Representation R G W) {m n : ActionCategory G Y} (f : m ⟶ n) :
    (ofRepresentation σ).map f = σ f.hom :=
  (rfl)

/-- *Invariant sections over a global quotient are equivariant maps.* A section {lean}`s` of the
trivial family over $`G \ltimes Y` is invariant exactly when, read as a map $`Y \to W`, it satisfies
$`s(g \cdot y) = \sigma(g)(s(y))`. -/
theorem mem_invariants_ofRepresentation_iff {σ : Representation R G W}
    {s : Π m : ActionCategory G Y, Trivial (ActionCategory G Y) W m} :
    s ∈ (ofRepresentation σ).invariants ↔
      ∀ (g : G) (y : Y), s (ActionCategory.objEquiv G Y (g • y)) =
        σ g (s (ActionCategory.objEquiv G Y y)) := by
  refine ⟨fun hs g y ↦ (hs (⟨g, rfl⟩ : ActionCategory.objEquiv G Y y ⟶ _)).symm,
    fun hs m n f ↦ ?_⟩
  -- The arrow `f` goes from the object of `y = m.back` to the object of `f.hom • y`.
  have hm : ActionCategory.objEquiv G Y m.back = m := ActionCategory.back_coe m
  have hn : ActionCategory.objEquiv G Y (f.hom • m.back) = n :=
    (congrArg (ActionCategory.objEquiv G Y) f.map_val).trans (ActionCategory.back_coe n)
  have h := hs f.hom m.back
  rw [hm, hn] at h
  exact h.symm

/-- *The sign representation over $`[\cdot/(\mathbb{Z}/2)]`.* Over the point with the action of
$`\mathbb{Z}^x`, the global quotient $`[\cdot/(\mathbb{Z}/2)]`, let the arrow labelled $`u = \pm1`
act on the trivial family with fibre {lean}`R` by multiplication by $`u`. When $`2 \ne 0` in a ring
{lean}`R` without zero divisors, this representation has no nonzero invariant section, although the
trivial family on the single object has the nowhere-vanishing section $`1`: the invariant sections
of a representation need not contain a frame. -/
theorem invariants_ofRepresentation_sign_eq_bot {R : Type*} [CommRing R] [NoZeroDivisors R]
    [NeZero (2 : R)] :
    (ofRepresentation (Y := PUnit) (Representation.ofDistribMulAction R ℤˣ R)).invariants = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun s hs ↦ funext fun m ↦ ?_
  -- The arrow labelled `-1` fixes the only point and acts on its fibre by `-1`.
  have h := mem_invariants_ofRepresentation_iff.1 hs (-1) m.back
  have hm : ActionCategory.objEquiv ℤˣ PUnit m.back = m := ActionCategory.back_coe m
  rw [Subsingleton.elim ((-1 : ℤˣ) • m.back) m.back, hm] at h
  simp only [Representation.ofDistribMulAction_apply_apply, Units.neg_smul, one_smul] at h
  have h2 : (2 : R) * s m = 0 := by linear_combination h
  exact (mul_eq_zero.1 h2).resolve_left two_ne_zero

end ActionCategory

end GroupoidRepresentation

end TauCeti
