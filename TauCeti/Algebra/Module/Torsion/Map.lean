/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import TauCeti.Algebra.Exact.Ladder
import scripts.DocRoles

set_option doc.verso true

/-!
# Linear maps on scalar and ideal torsion

Let $`r` be an element of a commutative semiring $`R`. A linear map $`f : M \to N` carries the
$`r`-torsion $`M[r]`, defined as {name}`Submodule.torsionBy` applied to $`R`, $`M` and $`r` into
$`N[r]`; its restriction {forward}`TauCeti.torsionByMap` applied to $`r` and $`f`, an $`R`-linear
map $`M[r] \to N[r]`, is the action on morphisms of the functor $`M \mapsto M[r]`, dual to Mathlib's
{name (scope := "Mathlib.RingTheory.QuotSMulTop")}`QuotSMulTop.map` for $`M \mapsto M / rM`. This
functor is left exact.

Along an exact sequence $`M_1 \to M_2 \to M_3` the map $`M_2[r] \to M_3[r]` is injective when
$`M_1 \to M_2` is injective and multiplication by $`r` is injective on $`M_1`, and it is surjective
when $`M_2 \to M_3` is surjective and multiplication by $`r` is surjective on $`M_1`. Hence a
surjection with uniquely $`r`-divisible kernel induces a bijection on $`r`-torsion, so every
$`r`-torsion point lifts uniquely.

The connecting map $`M_3[r] \to M_1 / rM_1` of a short exact sequence, and the six-term exact
sequence it completes, are in {module -checked}`TauCeti.Algebra.Module.Torsion.Snake`.

For any ideal $`I`, an $`R`-linear map also induces an $`R / I`-linear map on the submodules
annihilated by $`I`. For a maximal ideal this gives maps on socles over the residue field.

## Main definitions

* {forward}`TauCeti.torsionByMap`: the restriction (an $`R`-linear map from $`M[r]` to $`N[r]`) of a
  linear map.
* {forward}`TauCeti.torsionByLinearMap`: {forward}`TauCeti.torsionByMap` promoted to an
  $`R / (r)`-linear map.
* {forward}`LinearMap.torsionByIdeal`: the induced $`R / I`-linear map on $`I`-torsion.

## Main results

* {forward}`TauCeti.injective_torsionByMap`, {forward}`TauCeti.exact_torsionByMap`: $`M[r]` is left
  exact.
* {forward}`TauCeti.injective_torsionByMap_of_injective_smul`: along an exact sequence
  $`0 \to M_1 \to M_2 \to M_3`, the map $`M_2[r] \to M_3[r]` is injective when multiplication by
  $`r` is injective on $`M_1`.
* {forward}`TauCeti.surjective_torsionByMap_of_surjective_smul`: along an exact sequence
  $`M_1 \to M_2 \to M_3 \to 0`, the map $`M_2[r] \to M_3[r]` is surjective when multiplication by
  $`r` is surjective on $`M_1`.
* {forward}`Submodule.torsionBySet_eq_top_of_subset_annihilator`: the $`s`-torsion of $`M` is all of
  $`M` when $`s` annihilates $`M`.
* {forward}`TauCeti.bijective_torsionByMap_of_bijective_ker_smul`,
  {forward}`TauCeti.existsUnique_torsion_lift_of_bijective_ker_smul`: a surjection with uniquely
  $`r`-divisible kernel induces a bijection on $`r`-torsion and lifts $`r`-torsion uniquely.
-/

public section

open Function Submodule

namespace TauCeti

section Map

variable {R : Type*} [CommSemiring R] (r : R) {M N P : Type*} [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R P]

/-- A linear map carries {lean}`r`-torsion to {lean}`r`-torsion; this is its restriction (an
$`R`-linear map from $`M[r]` to $`N[r]`), the action on morphisms of the functor $`M \mapsto M[r]`
dual to {name (scope := "Mathlib.RingTheory.QuotSMulTop")}`QuotSMulTop.map`. -/
def torsionByMap (f : M →ₗ[R] N) : torsionBy R M r →ₗ[R] torsionBy R N r :=
  f.restrict fun x hx ↦ by
    rw [mem_torsionBy_iff] at hx ⊢
    rw [← map_smul, hx, map_zero]

@[simp]
theorem coe_torsionByMap_apply (f : M →ₗ[R] N) (x : torsionBy R M r) :
    (torsionByMap r f x : N) = f x :=
  (rfl)

@[simp]
theorem torsionByMap_id : torsionByMap r (LinearMap.id : M →ₗ[R] M) = LinearMap.id := by
  ext
  rfl

@[simp]
theorem torsionByMap_comp (g : N →ₗ[R] P) (f : M →ₗ[R] N) :
    torsionByMap r (g ∘ₗ f) = torsionByMap r g ∘ₗ torsionByMap r f := by
  ext
  rfl

@[simp]
theorem torsionByMap_zero : torsionByMap r (0 : M →ₗ[R] N) = 0 := by
  ext
  rfl

/-- The inclusion of the {lean}`r`-torsion intertwines {name}`torsionByMap` with the map itself. -/
theorem subtype_comp_torsionByMap (f : M →ₗ[R] N) :
    (torsionBy R N r).subtype ∘ₗ torsionByMap r f = f ∘ₗ (torsionBy R M r).subtype := by
  ext
  rfl

variable (M) in
/-- The {lean}`r`-torsion is the kernel of multiplication by {lean}`r`. -/
theorem exact_subtype_torsionBy :
    Exact (torsionBy R M r).subtype (DistribSMul.toLinearMap R M r) := fun x ↦
  ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact y.property⟩

variable {r}

/-- The restriction of an injective linear map to the {lean}`r`-torsion is injective. -/
theorem injective_torsionByMap {f : M →ₗ[R] N} (hf : Injective f) :
    Injective (torsionByMap r f) := fun _ _ h ↦
  Subtype.ext <| hf <| congrArg Subtype.val h

/-- *Left exactness of {lean}`r`-torsion*: if {lean}`f` is injective and {lean}`f`, {lean}`g` are
exact, then so are $`M[r] \to N[r] \to P[r]`. Only the injectivity of {lean}`f` is used, not the
surjectivity of {lean}`g`. -/
theorem exact_torsionByMap {f : M →ₗ[R] N} {g : N →ₗ[R] P} (hfg : Exact f g) (hf : Injective f) :
    Exact (torsionByMap r f) (torsionByMap r g) := by
  intro y
  constructor
  · intro hy
    obtain ⟨x, hx⟩ := (hfg y).1 (congrArg Subtype.val hy)
    have hrx : r • x = 0 := hf <| by
      rw [map_smul, hx, map_zero]
      exact (mem_torsionBy_iff _ _).1 y.property
    exact ⟨⟨x, (mem_torsionBy_iff _ _).2 hrx⟩, Subtype.ext hx⟩
  · rintro ⟨x, rfl⟩
    exact Subtype.ext <| hfg.apply_apply_eq_zero x

end Map

section Exact

variable {R : Type*} [CommSemiring R] {r : R} {M₁ M₂ M₃ : Type*} [AddCommMonoid M₁] [Module R M₁]
  [AddCommGroup M₂] [Module R M₂] [AddCommMonoid M₃] [Module R M₃] {f : M₁ →ₗ[R] M₂}
  {g : M₂ →ₗ[R] M₃}

/-- Along an exact sequence $`0 \to M_1 \to M_2 \to M_3`, if multiplication by {lean}`r` is
injective on {lean}`M₁`, then $`M_2[r] \to M_3[r]` is injective, since its kernel is the image of
$`M_1[r] = 0`. -/
theorem injective_torsionByMap_of_injective_smul (hfg : Exact f g) (hf : Injective f)
    (hr : Injective fun x : M₁ ↦ r • x) : Injective (torsionByMap r g) := fun x₁ x₂ h ↦ by
  -- `x₁ - x₂ ∈ M₂[r]` dies in `M₃[r]`, so it comes from `M₁[r] = 0` by left exactness; as `M₃`
  -- need not be a group, `g (x₁ - x₂) = 0` is computed as `g x₁ + g (-x₂) = g x₂ + g (-x₂) = g 0`
  have hd : (x₁ : M₂) - x₂ ∈ torsionBy R M₂ r := by
    simp [mem_torsionBy_iff, smul_sub, (mem_torsionBy_iff _ _).1 x₁.property,
      (mem_torsionBy_iff _ _).1 x₂.property]
  obtain ⟨w, hw⟩ := (exact_torsionByMap hfg hf ⟨_, hd⟩).1 <| Subtype.ext <| by
    have h' : g x₁ = g x₂ := by simpa using congrArg Subtype.val h
    simpa [sub_eq_add_neg, h'] using (map_add g (x₂ : M₂) (-x₂)).symm
  have hw0 : (w : M₁) = 0 := hr <| by simp
  exact Subtype.ext <| sub_eq_zero.1 <| by simpa [hw0] using (congrArg Subtype.val hw).symm

/-- Along an exact sequence $`M_1 \to M_2 \to M_3 \to 0`, if multiplication by {lean}`r` is
surjective on {lean}`M₁`, then $`M_2[r] \to M_3[r]` is surjective. The map $`M_1 \to M_2` need not
be injective. -/
theorem surjective_torsionByMap_of_surjective_smul (hfg : Exact f g) (hg : Surjective g)
    (hr : Surjective fun x : M₁ ↦ r • x) : Surjective (torsionByMap r g) := fun x ↦ by
  -- a lift `y` of `x` has `g (r • y) = 0`; correct it by the image of `M₁ = r • M₁`
  obtain ⟨y, hy⟩ := hg x
  obtain ⟨w, hw, hgw⟩ := Exact.exists_apply_eq_zero_and_apply_eq_of_surjective
    (f := f.toAddMonoidHom) (g := g.toAddMonoidHom) (f' := f.toAddMonoidHom)
    (g' := g.toAddMonoidHom) (α := DistribSMul.toAddMonoidHom M₁ r)
    (β := DistribSMul.toAddMonoidHom M₂ r) (γ := DistribSMul.toAddMonoidHom M₃ r) hfg
    hfg.apply_apply_eq_zero hr (fun x ↦ (map_smul f r x).symm)
    (fun x ↦ (map_smul g r x).symm) (y := y) (by simp [hy])
  exact ⟨⟨y + f w, (mem_torsionBy_iff _ _).2 (by simpa using hw)⟩,
    Subtype.ext (by simpa [hy] using hgw)⟩

end Exact

end TauCeti

section QuotientLinear

namespace TauCeti

variable {R : Type*} [CommRing R] (r : R) {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [Module R M₁]
  [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₃] [Module R M₃]

/-- {name}`TauCeti.torsionByMap` promoted to an $`R / (r)`-linear map on {lean}`r`-torsion
submodules. -/
noncomputable def torsionByLinearMap (f : M₁ →ₗ[R] M₂) :
    torsionBy R M₁ r →ₗ[R ⧸ Ideal.span {r}] torsionBy R M₂ r :=
  LinearMap.extendScalarsOfSurjective Ideal.Quotient.mk_surjective (torsionByMap r f)

@[simp]
theorem coe_torsionByLinearMap (f : M₁ →ₗ[R] M₂) :
    ⇑(torsionByLinearMap r f) = ⇑(torsionByMap r f) := (rfl)

@[simp]
theorem torsionByLinearMap_id :
    torsionByLinearMap r (LinearMap.id : M₁ →ₗ[R] M₁) = LinearMap.id :=
  LinearMap.ext fun _ ↦ rfl

@[simp]
theorem torsionByLinearMap_comp (g : M₂ →ₗ[R] M₃) (f : M₁ →ₗ[R] M₂) :
    torsionByLinearMap r (g ∘ₗ f) = torsionByLinearMap r g ∘ₗ torsionByLinearMap r f :=
  LinearMap.ext fun _ ↦ rfl

@[simp]
theorem torsionByLinearMap_zero : torsionByLinearMap r (0 : M₁ →ₗ[R] M₂) = 0 :=
  LinearMap.ext fun _ ↦ rfl

end TauCeti

/-- If every scalar of {lean}`s` annihilates {lean}`M`, then the {lean}`s`-torsion of {lean}`M` is
all of {lean}`M`. -/
theorem Submodule.torsionBySet_eq_top_of_subset_annihilator {R M : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] {s : Set R} (hs : s ⊆ Module.annihilator R M) :
    torsionBySet R M s = ⊤ :=
  (Module.isTorsionBySet_iff_torsionBySet_eq_top s).1
    ((Module.isTorsionBySet_iff_subset_annihilator R M).2 hs)

namespace LinearMap

variable {A M N P : Type*} [CommRing A] [AddCommGroup M] [Module A M]
  [AddCommGroup N] [Module A N] [AddCommGroup P] [Module A P]

/-- A linear map preserves the submodule annihilated by a set of scalars. -/
theorem mapsTo_torsionBySet {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] (f : M →ₗ[R] N) (s : Set R) :
    Set.MapsTo f (torsionBySet R M s) (torsionBySet R N s) :=
  fun {_} hx ↦ (mem_torsionBySet_iff _ _).mpr fun a ↦ by
    rw [← map_smul, (mem_torsionBySet_iff _ _).mp hx a, map_zero]

/-- The restriction of a linear map to the submodules annihilated by an ideal, with scalars
in the quotient ring. -/
def torsionByIdeal (f : M →ₗ[A] N) (I : Ideal A) :
    torsionBySet A M I →ₗ[A ⧸ I] torsionBySet A N I :=
  extendScalarsOfSurjective Ideal.Quotient.mk_surjective <|
    f.restrict fun _ hx ↦ f.mapsTo_torsionBySet I hx

@[simp]
theorem coe_torsionByIdeal_apply (f : M →ₗ[A] N) (I : Ideal A) (x : torsionBySet A M I) :
    (f.torsionByIdeal I x : N) = f x := (rfl)

@[simp]
theorem torsionByIdeal_id (I : Ideal A) :
    (LinearMap.id (R := A) (M := M)).torsionByIdeal I = LinearMap.id :=
  LinearMap.ext fun _ ↦ rfl

@[simp]
theorem torsionByIdeal_comp (g : N →ₗ[A] P) (f : M →ₗ[A] N) (I : Ideal A) :
    (g ∘ₗ f).torsionByIdeal I = g.torsionByIdeal I ∘ₗ f.torsionByIdeal I :=
  LinearMap.ext fun _ ↦ rfl

/-- Injectivity on ideal torsion tests whether the kernel contains any nonzero element killed
by the ideal. -/
theorem injective_torsionByIdeal_iff (f : M →ₗ[A] N) (I : Ideal A) :
    Function.Injective (f.torsionByIdeal I) ↔ Disjoint (torsionBySet A M I) f.ker :=
  injective_restrict_iff (f := f) (p := torsionBySet A M I) (q := torsionBySet A N I)
    (fun _ hx ↦ f.mapsTo_torsionBySet I hx)

end LinearMap

end QuotientLinear

namespace TauCeti

section Lift

variable {R : Type*} [CommSemiring R] (r : R) {M N : Type*}
  [AddCommGroup M] [Module R M] [AddCommMonoid N] [Module R N]

/-- A surjective linear map induces a bijection on {lean}`r`-torsion when multiplication
by {lean}`r` is bijective on its kernel. -/
theorem bijective_torsionByMap_of_bijective_ker_smul (f : M →ₗ[R] N)
    (hf : Surjective f) (hr : Bijective fun x : LinearMap.ker f ↦ r • x) :
    Bijective (torsionByMap r f) :=
  -- Mathlib's `LinearMap.exact_subtype_ker_map` assumes a ring
  have hex : Exact (LinearMap.ker f).subtype f :=
    LinearMap.exact_iff.2 (LinearMap.ker f).range_subtype.symm
  ⟨injective_torsionByMap_of_injective_smul hex (LinearMap.ker f).injective_subtype hr.1,
    surjective_torsionByMap_of_surjective_smul hex hf hr.2⟩

/-- A surjective linear map whose kernel is uniquely divisible by {lean}`r` lifts every
{lean}`r`-torsion point uniquely to an {lean}`r`-torsion point. -/
theorem existsUnique_torsion_lift_of_bijective_ker_smul (f : M →ₗ[R] N)
    (hf : Surjective f) (hr : Bijective fun x : LinearMap.ker f ↦ r • x)
    (y : N) (hy : r • y = 0) : ∃! x : M, r • x = 0 ∧ f x = y := by
  obtain ⟨x, hx, huniq⟩ :=
    (bijective_torsionByMap_of_bijective_ker_smul r f hf hr).existsUnique
      ⟨y, (mem_torsionBy_iff _ _).mpr hy⟩
  refine ⟨x, ⟨(mem_torsionBy_iff _ _).mp x.property, congrArg Subtype.val hx⟩, fun z hz ↦ ?_⟩
  exact congrArg Subtype.val (huniq ⟨z, (mem_torsionBy_iff _ _).mpr hz.1⟩ (Subtype.ext hz.2))

end Lift

end TauCeti
