/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.GroupTheory.OrderOfElement
import scripts.DocRoles

set_option doc.verso true

/-!
# Basic Galois theory extensions and quadratic extensions

This file collects extensions to {module}`Mathlib.FieldTheory.Galois.Basic`:
* {forward}`IsGalois.tower_bot_of_normal`: in a tower $`K \subseteq L \subseteq M` with $`M / K`
  Galois and $`L / K` normal, $`L / K` is Galois.
* {forward}`IntermediateField.coe_fixingSubgroupEquiv_symm`,
  {forward}`IntermediateField.restrictScalars_fixingSubgroupEquiv`:
  {name}`IntermediateField.fixingSubgroupEquiv` matches $`\operatorname{Gal}(E/K)` with the fixing
  subgroup of $`K` in $`\operatorname{Gal}(E/F)` by restriction of scalars; in particular
  {forward}`IntermediateField.restrictScalars_mem_fixingSubgroup`.
* {forward}`AlgEquiv.mem_zpowers_iff_exists_lt_finrank_eq_pow`: an automorphism $`\tau` of a finite
  extension $`L / K` is a power of $`g` if and only if it is $`g^p` for some $`p < [L : K]`, since
  $`\operatorname{orderOf}(g) \le \#\operatorname{Aut}(L/K) \le [L : K]`.
* Material for a quadratic extension $`L / K`: it has at most two automorphisms, so the identity and
  any one nontrivial automorphism exhaust $`\operatorname{Gal}(L/K)` and every automorphism is an
  involution (registered as the instance {forward}`Algebra.IsQuadraticExtension.ringHomInvPair`). A
  nontrivial automorphism makes $`L/K` Galois, so an element it fixes lies in the base field. Only
  the existence of a nontrivial automorphism (equivalently, $`\operatorname{Gal}(L/K)` having
  exactly two elements) assumes separability.
  {forward}`Algebra.IsQuadraticExtension.quadraticCharacter` records the resulting monoid
  homomorphism from $`\operatorname{Gal}(L/K)` to $`\mathbb{Z}^\times` — the identity to $`1`, a
  nontrivial automorphism to $`-1`. It is there so that a quantity alternating with the Galois
  action can be described uniformly in $`\sigma` rather than by cases;
  {name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.QuadraticTwist.Basic")}`WeierstrassCurve.quadraticTwistPointEquiv_map_eq_quadraticCharacter_smul_map`
  is the intended consumer. Mathlib's
  {name (scope := "Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic")}`quadraticChar` is a
  different object — the Legendre symbol of a finite field, not a character of a Galois group.

Mathlib already supplies the surrounding structure: {name}`Algebra.IsQuadraticExtension` makes
$`L/K` finite and normal ({name}`Algebra.IsQuadraticExtension.normal`), hence Galois with
separability ({name}`Algebra.IsQuadraticExtension.isGalois`); {name}`IsGalois.card_aut_eq_finrank`
counts the automorphisms and {name}`IsGalois.mem_range_algebraMap_iff_fixed` characterises the base
field.

These are the descent inputs for quadratic twists, consumed by
{module -checked}`TauCeti.AlgebraicGeometry.EllipticCurve.GaloisDescent` and by
{module -checked}`TauCeti.RingTheory.Norm.Quadratic`, which expresses the trace and norm of a
quadratic extension through a nontrivial automorphism.

Adapted from the FLT project
([ImperialCollegeLondon/FLT](https://github.com/ImperialCollegeLondon/FLT),
[FLT/Mathlib/FieldTheory/Galois/Basic.lean](https://github.com/ImperialCollegeLondon/FLT/blob/bc2fe8ff7396/FLT/Mathlib/FieldTheory/Galois/Basic.lean)
at commit bc2fe8ff7396, FLT PR #1088, Apache 2.0). That file's own header names Kevin Buzzard
and Claude as authors; following this repository's convention for adapted material, the upstream
authorship is credited here rather than in the copyright header. Only the results consumed
downstream are adapted here; {forward}`AlgEquiv.mem_zpowers_iff_exists_lt_finrank_eq_pow` and the
three fixing-subgroup lemmas are not part of the adapted material.
-/

public section

section Tower

/-- In a tower $`K \subseteq L \subseteq M` with $`M / K` Galois and $`L / K` normal, $`L / K` is
Galois. -/
theorem IsGalois.tower_bot_of_normal (K L M : Type*) [Field K] [Field L] [Field M]
    [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]
    [IsGalois K M] [Normal K L] : IsGalois K L :=
  have := Algebra.isSeparable_tower_bot_of_isSeparable K L M
  ⟨⟩

end Tower

section FixingSubgroupEquiv

namespace IntermediateField

variable {F E : Type*} [Field F] [Field E] [Algebra F E] (K : IntermediateField F E)

/-- Under {name}`IntermediateField.fixingSubgroupEquiv`, an automorphism of $`E / K` corresponds to
itself, viewed as an automorphism of $`E / F`. -/
@[simp]
theorem coe_fixingSubgroupEquiv_symm (τ : Gal(E/K)) :
    (K.fixingSubgroupEquiv.symm τ : Gal(E/F)) = τ.restrictScalars F :=
  AlgEquiv.ext fun y ↦ congrFun (coe_fixingSubgroupEquiv_symm_apply K τ) y

/-- An automorphism of $`E / K`, viewed as an automorphism of $`E / F`, fixes {lean}`K`. -/
theorem restrictScalars_mem_fixingSubgroup (τ : Gal(E/K)) :
    τ.restrictScalars F ∈ K.fixingSubgroup :=
  K.coe_fixingSubgroupEquiv_symm τ ▸ (K.fixingSubgroupEquiv.symm τ).property

/-- An element of the fixing subgroup of {lean}`K` is recovered from the automorphism of $`E / K` it
defines by restricting scalars to {lean}`F`. -/
@[simp]
theorem restrictScalars_fixingSubgroupEquiv (σ : K.fixingSubgroup) :
    (K.fixingSubgroupEquiv σ).restrictScalars F = σ :=
  AlgEquiv.ext fun y ↦ congrFun (coe_fixingSubgroupEquiv_apply K σ) y

end IntermediateField

end FixingSubgroupEquiv

section Powers

namespace AlgEquiv

open Module

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]

/-- An automorphism {lean}`τ` of a finite extension $`L / K` is a power of {lean}`g` if and only if
it is $`g^p` for some $`p` below the degree. -/
theorem mem_zpowers_iff_exists_lt_finrank_eq_pow {g τ : L ≃ₐ[K] L} :
    τ ∈ Subgroup.zpowers g ↔ ∃ p < finrank K L, τ = g ^ p := by
  classical
  refine ⟨fun h ↦ ?_, fun ⟨p, _, hp⟩ ↦ hp ▸ Subgroup.npow_mem_zpowers g p⟩
  obtain ⟨p, hp, hpτ⟩ := Finset.mem_image.1 (mem_zpowers_iff_mem_range_orderOf.1 h)
  exact ⟨p, (Finset.mem_range.1 hp).trans_le (orderOf_le_card_univ.trans card_le), hpτ.symm⟩

end AlgEquiv

end Powers

section Quadratic

variable (K L : Type*) [Field K] [Field L] [Algebra K L] [Algebra.IsQuadraticExtension K L]

namespace Algebra.IsQuadraticExtension

/-- A quadratic extension has at most two automorphisms. -/
theorem card_algEquiv_le_two : Nat.card (L ≃ₐ[K] L) ≤ 2 := by
  simpa [Nat.card_eq_fintype_card, finrank_eq_two] using AlgEquiv.card_le (F := K) (K := L)

/-- A separable quadratic extension has exactly two automorphisms. -/
theorem card_algEquiv_eq_two [Algebra.IsSeparable K L] : Nat.card (L ≃ₐ[K] L) = 2 :=
  (IsGalois.card_aut_eq_finrank K L).trans (finrank_eq_two K L)

/-- The only automorphisms of a quadratic extension are the identity and any given nontrivial
automorphism. -/
theorem algEquiv_eq_one_or_eq {σ : L ≃ₐ[K] L} (hσ : σ ≠ 1) (φ : L ≃ₐ[K] L) : φ = 1 ∨ φ = σ := by
  have : Nontrivial (L ≃ₐ[K] L) := ⟨σ, 1, hσ⟩
  have h2 := (card_algEquiv_le_two K L).antisymm Finite.one_lt_card
  exact or_iff_not_imp_left.mpr fun h1 ↦ ((Nat.card_eq_two_iff' 1).mp h2).unique h1 hσ

/-- *Every automorphism of a quadratic extension is an involution.* $`\operatorname{Gal}(L/K)` has
order at most two, so this needs no nontriviality hypothesis: it holds for the identity as well. -/
@[simp]
theorem algEquiv_mul_self (σ : L ≃ₐ[K] L) : σ * σ = 1 := by
  rcases eq_or_ne σ 1 with rfl | hσ
  · exact one_mul 1
  · exact (algEquiv_eq_one_or_eq K L hσ (σ * σ)).resolve_right (by simpa using hσ)

/-- An automorphism of a quadratic extension is its own inverse as a ring homomorphism, by
{name}`algEquiv_mul_self`. This lets {lean}`σ`-sesquilinear constructions requiring
{lean}`RingHomInvPair (σ : L →+* L) (σ : L →+* L)` apply to any $`\sigma : \operatorname{Gal}(L/K)`.
-/
instance ringHomInvPair (σ : L ≃ₐ[K] L) : RingHomInvPair (σ : L →+* L) (σ : L →+* L) :=
  have h (x : L) : σ (σ x) = x := by
    rw [← AlgEquiv.mul_apply, algEquiv_mul_self, AlgEquiv.one_apply]
  ⟨RingHom.ext h, RingHom.ext h⟩

/-- The nontrivial automorphism of a quadratic extension has order $`2`. -/
theorem orderOf_algEquiv_eq_two {σ : L ≃ₐ[K] L} (hσ : σ ≠ 1) : orderOf σ = 2 :=
  orderOf_eq_prime (by rw [sq, algEquiv_mul_self]) hσ

/-- A quadratic extension with a nontrivial automorphism is Galois: $`\operatorname{Gal}(L/K)` then
has order $`2 = [L : K]`. This is how the results below avoid assuming separability. -/
theorem isGalois_of_algEquiv_ne_one {σ : L ≃ₐ[K] L} (hσ : σ ≠ 1) : IsGalois K L :=
  have : Nontrivial (L ≃ₐ[K] L) := ⟨σ, 1, hσ⟩
  .of_card_aut_eq_finrank K L <|
    ((card_algEquiv_le_two K L).antisymm Finite.one_lt_card).trans (finrank_eq_two K L).symm

/-- *The base field of a quadratic extension is the fixed field of any nontrivial automorphism.* An
element fixed by a nontrivial automorphism — hence, $`\operatorname{Gal}(L/K)` having order two, by
all of $`\operatorname{Gal}(L/K)` — lies in the base field, and conversely. -/
theorem mem_range_algebraMap_iff_apply_eq_self {σ : L ≃ₐ[K] L} (hσ : σ ≠ 1) {x : L} :
    x ∈ Set.range (algebraMap K L) ↔ σ x = x := by
  refine ⟨fun ⟨y, hy⟩ ↦ hy ▸ σ.commutes y, fun hx ↦ ?_⟩
  have := isGalois_of_algEquiv_ne_one K L hσ
  refine (IsGalois.mem_range_algebraMap_iff_fixed x).mpr fun φ ↦ ?_
  rcases algEquiv_eq_one_or_eq K L hσ φ with rfl | rfl <;> simp_all

/-- *A nontrivial automorphism of a quadratic extension moves every element outside the base
field.* The difference {lean}`σ x - x` is the square root of the discriminant of {lean}`x`'s minimal
polynomial, so this is exactly the nondegeneracy that makes such an {lean}`x` a generator. -/
theorem apply_sub_self_ne_zero {σ : L ≃ₐ[K] L} (hσ : σ ≠ 1) {x : L}
    (hx : x ∉ Set.range (algebraMap K L)) : σ x - x ≠ 0 :=
  sub_ne_zero.mpr fun heq ↦ hx ((mem_range_algebraMap_iff_apply_eq_self K L hσ).mpr heq)

/-- A separable quadratic extension has a nontrivial automorphism. -/
theorem exists_algEquiv_ne_one [Algebra.IsSeparable K L] : ∃ σ : L ≃ₐ[K] L, σ ≠ 1 :=
  ((Nat.card_eq_two_iff' 1).mp (card_algEquiv_eq_two K L)).exists

/-- The automorphism group of a quadratic extension with a nontrivial automorphism {lean}`σ`
consists of the identity and {lean}`σ`. -/
theorem univ_eq_pair [DecidableEq (L ≃ₐ[K] L)] {σ : L ≃ₐ[K] L} (hσ : σ ≠ 1) :
    (Finset.univ : Finset (L ≃ₐ[K] L)) = {1, σ} :=
  (Finset.eq_univ_of_forall fun φ ↦ by simpa using algEquiv_eq_one_or_eq K L hσ φ).symm

/-! ## The quadratic character -/

open scoped Classical in
/-- *The quadratic character of a quadratic extension*: the identity goes to $`1` and a nontrivial
automorphism, if there is one, to $`-1`. $`\operatorname{Gal}(L/K)` has order at most two, so this
is injective, but the point of packaging it as a {name}`MonoidHom` is that a statement which
alternates in $`\sigma` — a Galois action twisted by the extension, as for the points of a quadratic
twist — can then be written uniformly in $`\sigma` instead of split into a fixed and a moved branch
by every consumer. -/
noncomputable def quadraticCharacter : (L ≃ₐ[K] L) →* ℤˣ where
  toFun σ := if σ = 1 then 1 else -1
  map_one' := by simp
  map_mul' σ τ := by
    rcases eq_or_ne σ 1 with rfl | hσ
    · simp
    · rcases algEquiv_eq_one_or_eq K L hσ τ with rfl | rfl <;> simp [hσ]

/-- The quadratic character detects the identity: it takes the value $`1` exactly there. -/
@[simp]
theorem quadraticCharacter_eq_one_iff {σ : L ≃ₐ[K] L} :
    quadraticCharacter K L σ = 1 ↔ σ = 1 := by
  classical
  simp [quadraticCharacter]

/-- The quadratic character takes the value $`-1` exactly off the identity, there being nowhere
else to go in $`\mathbb{Z}^x`. -/
@[simp]
theorem quadraticCharacter_eq_neg_one_iff {σ : L ≃ₐ[K] L} :
    quadraticCharacter K L σ = -1 ↔ σ ≠ 1 := by
  classical
  simp [quadraticCharacter]

end Algebra.IsQuadraticExtension

end Quadratic

end
