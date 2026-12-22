/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.RestrictScalars
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Ideal.Maps
import scripts.DocRoles

set_option doc.verso true

/-!
# Algebra towers: restriction of scalars and reversing a tower

Restricting the scalars of an $`S`-algebra homomorphism along $`R \to S`
({name}`AlgHom.restrictScalars`) commutes with composition. Mathlib records injectivity of
{name}`AlgHom.restrictScalars` and its interaction with the underlying ring and linear maps, but not
this composition law, which is what a rewrite needs when a composite homomorphism is restricted and
then fed to a construction that is functorial in $`R`-algebra homomorphisms.

When {name}`algebraMap` from $`R` to $`S` has a right inverse {name}`algebraMap` from $`S` to $`R`,
for instance when it is bijective, a tower $`R \to S \to M` can be reversed to a tower
$`S \to R \to M`, so that invariants of $`M` relative to two isomorphic base rings can be compared
through tower formulas in both directions.

An $`R`-algebra structure on an $`S`-algebra $`A` is determined by the scalar tower condition: every
$`R`-algebra structure with {name}`IsScalarTower` for $`R`, $`S`, $`A` is the one obtained by
restricting scalars along $`R \to S`. This identifies a restricted-scalars structure, such as the
real algebra structure on operators over an
{name (scope := "Mathlib.Analysis.RCLike.Basic")}`RCLike` field, with the structure an instance
provides in a concrete case.

## Main results

* {forward}`LinearMap.restrictScalars_extendScalarsOfSurjective` and
  {forward}`LinearMap.extendScalarsOfSurjectiveEquiv_symm_apply` identify restriction of scalars
  as the inverse of extension along a surjective algebra map.
* {forward}`AlgEquiv.restrictScalars_smul` and {forward}`AlgEquiv.restrictScalarsHom_smul`:
  restricting the base ring preserves the action of an automorphism on the algebra.
* {forward}`AlgHom.restrictScalars_self` identifies {name}`AlgHom.restrictScalars` applied to $`S`
  and $`f` with $`f` for an $`S`-algebra homomorphism restricted along the identity.
* {forward}`AlgHom.restrictScalars_comp`:
  $`\operatorname{restrictScalars}_R(f \circ g) = \operatorname{restrictScalars}_R(f) \circ \operatorname{restrictScalars}_R(g)`.
* {forward}`TauCeti.IsScalarTower.toAlgHom_self`: the structure map from an algebra to itself is the
  identity as a homomorphism over the base.
* {forward}`IsScalarTower.of_algebraMap_rightInverse`: a tower $`R \to S \to M` gives a tower
  $`S \to R \to M` when {name}`algebraMap` from $`S` to $`R` is a right inverse of
  {name}`algebraMap` from $`R` to $`S`.
* {forward}`Algebra.restrictScalars_eq`: an $`R`-algebra structure on $`A` compatible with the
  $`S`-algebra structure is {name}`Algebra.restrictScalars` for $`R`, $`S`, $`A`.
* {forward}`AlgEquiv.toRingEquiv_algebraMap_of_tower`: an $`S`-algebra isomorphism fixes the image
  of $`R`, stated as a compatibility of the underlying ring isomorphism along {name}`RingEquiv.refl`
  on $`R`.
* {forward}`AlgHom.isScalarTower_compHom`: restricting a module action along an $`R`-algebra
  homomorphism preserves the scalar tower with $`R`.
* {forward}`AlgHom.lsmul_compHom`: for the module structure defined by a representation $`\varphi`,
  an $`R`-algebra homomorphism from $`A` to {name}`Module.End` of $`M` over $`R`, the action
  {name}`Algebra.lsmul` over $`R`, $`R` on $`M` is $`\varphi`.
* {forward}`AlgHom.exists_linearEquiv_iff_nonempty_linearEquiv`: a linear equivalence intertwining
  two representations exists if and only if the modules they define are isomorphic.
* {forward}`IsScalarTower.linearMap_eq_restrictScalars_comp`: in a tower $`R \to S \to A`, the
  structure map $`R \to A` is the composite of $`R \to S` and $`S \to A` as $`R`-linear maps.
* {forward}`Submodule.annihilator_restrictScalars_span`: extending an $`A`-submodule $`N` by an
  $`A`-algebra $`R` preserves its $`A`-annihilator.
* {forward}`Module.IsTorsionBySet.span`: if $`s \subseteq A` annihilates $`N`, it also annihilates
  the $`R`-span of $`N`.
* {forward}`SMulCommClass.of_isScalarTower_of_isScalarTower`: consecutive scalar towers
  $`R \to S \to N` and $`S \to K \to N` with $`K` a commutative monoid induce {name}`SMulCommClass`
  for $`R`, $`K`, $`N`.
* {forward}`IsScalarTower.pow_smul_eq_algebraMap_add_of_le`: scaling an equation
  $`r^j \cdot z = \operatorname{algebraMap}_{A,B}(a) + r^{j+m} \cdot w` in a scalar tower
  $`S \to A \to B` up to any exponent $`k \ge j`.
-/

public section

namespace LinearMap

variable {R S M N : Type*} [CommSemiring R] [Semiring S] [Algebra R S]
  [AddCommMonoid M] [Module R M] [Module S M] [IsScalarTower R S M]
  [AddCommMonoid N] [Module R N] [Module S N] [IsScalarTower R S N]
  (h : Function.Surjective (algebraMap R S))

/-- Restricting scalars after extension along a surjective algebra map recovers the
original linear map. -/
@[simp]
theorem restrictScalars_extendScalarsOfSurjective (f : M →ₗ[R] N) :
    (f.extendScalarsOfSurjective h).restrictScalars R = f := by
  ext x
  rw [restrictScalars_apply, extendScalarsOfSurjective_apply]

/-- The inverse of extension along a surjective algebra map is restriction of scalars. -/
@[simp]
theorem extendScalarsOfSurjectiveEquiv_symm_apply (f : M →ₗ[S] N) :
    (extendScalarsOfSurjectiveEquiv h).symm f = f.restrictScalars R := by
  apply (extendScalarsOfSurjectiveEquiv (M := M) (N := N) h).symm_apply_eq.mpr
  exact restrictScalars_injective R
    (restrictScalars_extendScalarsOfSurjective h (f.restrictScalars R)).symm

end LinearMap

/-- The structure map of an algebra to itself is the identity as a homomorphism over the base. -/
@[simp]
theorem TauCeti.IsScalarTower.toAlgHom_self (R S : Type*) [CommSemiring R] [CommSemiring S]
    [Algebra R S] : IsScalarTower.toAlgHom R S S = AlgHom.id R S :=
  AlgHom.ext fun s ↦ Algebra.algebraMap_self_apply s

variable {R S A B C : Type*} [CommSemiring R] [CommSemiring S] [Semiring A] [Semiring B]
  [Semiring C] [Algebra R S] [Algebra S A] [Algebra S B] [Algebra S C] [Algebra R A] [Algebra R B]
  [Algebra R C] [IsScalarTower R S A] [IsScalarTower R S B] [IsScalarTower R S C]

/-- Restricting the scalar ring preserves the action of an algebra automorphism. -/
@[simp]
theorem AlgEquiv.restrictScalars_smul (g : A ≃ₐ[S] A) (x : A) :
    g.restrictScalars R • x = g • x :=
  AlgEquiv.restrictScalars_apply R g x

/-- The restriction homomorphism acts on elements by the original automorphism. -/
-- `simp` already uses `restrictScalarsHom_apply` followed by `restrictScalars_smul`.
theorem AlgEquiv.restrictScalarsHom_smul (g : A ≃ₐ[S] A) (x : A) :
    AlgEquiv.restrictScalarsHom R g • x = g • x := by
  rw [AlgEquiv.restrictScalarsHom_apply, AlgEquiv.restrictScalars_smul]

/-- Restricting an {lean}`S`-algebra homomorphism along the identity of {lean}`S` leaves it
unchanged. -/
@[simp]
theorem AlgHom.restrictScalars_self (f : A →ₐ[S] B) : f.restrictScalars S = f :=
  AlgHom.ext (AlgHom.restrictScalars_apply S f)

/-- Restricting scalars of a composite algebra homomorphism gives the composite of the restricted
algebra homomorphisms. -/
@[simp]
theorem AlgHom.restrictScalars_comp (f : B →ₐ[S] C) (g : A →ₐ[S] B) :
    (f.comp g).restrictScalars R = (f.restrictScalars R).comp (g.restrictScalars R) :=
  rfl

/-- A tower $`R \to S \to M` gives a tower $`S \to R \to M` when {lean}`algebraMap S R` is a right
inverse of {lean}`algebraMap R S`. Here {lean}`M` is any type with an action of {lean}`S` and a
scalar multiplication by {lean}`R`, for instance an {lean}`S`-algebra or an {lean}`S`-module; the
tower makes {lean}`R` act through {lean}`algebraMap R S`. -/
theorem IsScalarTower.of_algebraMap_rightInverse {M : Type*} [SMul R M] [MulAction S M]
    [IsScalarTower R S M] [Algebra S R]
    (h : Function.RightInverse (algebraMap S R) (algebraMap R S)) : IsScalarTower S R M :=
  ⟨fun s r m ↦ by
    rw [← algebraMap_smul S (s • r) m, ← algebraMap_smul S r m, Algebra.smul_def, map_mul, h s,
      mul_smul]⟩

/-- An {lean}`R`-algebra structure on the {lean}`S`-algebra {lean}`A` forming a scalar tower
$`R \to S \to A` is the one obtained by restricting scalars along $`R \to S`. -/
theorem Algebra.restrictScalars_eq : Algebra.restrictScalars R S A = ‹Algebra R A› :=
  Algebra.algebra_ext _ _ fun r ↦ (IsScalarTower.algebraMap_apply R S A r).symm

/-- *An isomorphism of {lean}`S`-algebras fixes the constants* of a scalar tower $`R \to S`, in the
form $`\tau(\operatorname{algebraMap}_{R,A}(c)) = \operatorname{algebraMap}_{R,B}(\sigma(c))` with
$`\tau` being {lean}`e.toRingEquiv` and $`\sigma` being {lean}`RingEquiv.refl R`. This is the
compatibility hypothesis of semilinear transports such as
{name (scope := "TauCeti.FieldTheory.FunctionField.Place.Equiv")}`TauCeti.Place.equivOfRingEquiv`,
which {name}`AlgEquiv.commutes` matches only up to unfolding. -/
theorem AlgEquiv.toRingEquiv_algebraMap_of_tower (e : A ≃ₐ[S] B) (c : R) :
    e.toRingEquiv (algebraMap R A c) = algebraMap R B (RingEquiv.refl R c) :=
  (e.restrictScalars R).commutes c

/-- Restricting a module action along an {lean}`R`-algebra homomorphism preserves the scalar tower
with {lean}`R`. -/
theorem AlgHom.isScalarTower_compHom {R A B M : Type*} [CommSemiring R] [Semiring A] [Semiring B]
    [Algebra R A] [Algebra R B] [AddCommMonoid M] [Module R M] [Module B M] [IsScalarTower R B M]
    (f : A →ₐ[R] B) :
    let : Module A M := Module.compHom M f.toRingHom
    IsScalarTower R A M := by
  let : Module A M := Module.compHom M f.toRingHom
  exact IsScalarTower.of_algebraMap_smul fun r m ↦ by
    simp [MulAction.compHom_smul_def, algebraMap_smul]

/-- Making {lean}`M` an {lean}`A`-module through a representation
{lean}`φ : A →ₐ[R] Module.End R M`, the action {name}`Algebra.lsmul` over $`R`, $`R` on $`M` of
{lean}`A` on {lean}`M` is {lean}`φ` itself. -/
theorem AlgHom.lsmul_compHom {R A M : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [AddCommMonoid M] [Module R M] (φ : A →ₐ[R] Module.End R M) :
    letI : Module A M := Module.compHom M φ.toRingHom
    haveI := φ.isScalarTower_compHom (M := M)
    Algebra.lsmul R R M = φ := by
  let : Module A M := Module.compHom M φ.toRingHom
  have := φ.isScalarTower_compHom (M := M)
  ext a x
  rw [Algebra.lsmul_coe]
  exact MulAction.compHom_smul_def _ _ _

/-- An {lean}`R`-linear equivalence intertwining two representations {lean}`φ` and {lean}`ψ` of
{lean}`A` exists if and only if the {lean}`A`-modules they define through {name}`Module.compHom` are
isomorphic. -/
theorem AlgHom.exists_linearEquiv_iff_nonempty_linearEquiv {R A M N : Type*} [CommSemiring R]
    [Semiring A] [Algebra R A] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    (φ : A →ₐ[R] Module.End R M) (ψ : A →ₐ[R] Module.End R N) :
    letI : Module A M := Module.compHom M φ.toRingHom
    letI : Module A N := Module.compHom N ψ.toRingHom
    (∃ f : M ≃ₗ[R] N, ∀ a x, f (φ a x) = ψ a (f x)) ↔ Nonempty (M ≃ₗ[A] N) := by
  let : Module A M := Module.compHom M φ.toRingHom
  let : Module A N := Module.compHom N ψ.toRingHom
  have := φ.isScalarTower_compHom (M := M)
  have := ψ.isScalarTower_compHom (M := N)
  refine ⟨fun ⟨f, hf⟩ ↦ ⟨{ f with map_smul' := fun a x ↦ ?_ }⟩,
    fun ⟨e⟩ ↦ ⟨e.restrictScalars R, fun a x ↦ ?_⟩⟩
  · simpa [MulAction.compHom_smul_def] using hf a x
  · rw [LinearEquiv.restrictScalars_apply, LinearEquiv.restrictScalars_apply]
    simpa [MulAction.compHom_smul_def] using e.map_smul a x

variable (R S A) in
/-- In a tower $`R \to S \to A`, the structure map $`R \to A` is the composite of $`R \to S` and
$`S \to A`, as {lean}`R`-linear maps. -/
theorem IsScalarTower.linearMap_eq_restrictScalars_comp :
    Algebra.linearMap R A = (Algebra.linearMap S A).restrictScalars R ∘ₗ Algebra.linearMap R S := by
  ext
  simp

/-- Extending an {lean}`A`-submodule {lean}`N` to its {lean}`R`-span along an {lean}`A`-algebra
{lean}`R` preserves its {lean}`A`-annihilator. -/
@[simp]
theorem Submodule.annihilator_restrictScalars_span {A R M : Type*} [CommSemiring A] [Semiring R]
    [Algebra A R] [AddCommMonoid M] [Module A M] [Module R M] [IsScalarTower A R M]
    (N : Submodule A M) :
    ((Submodule.span R (N : Set M)).restrictScalars A).annihilator = N.annihilator := by
  refine le_antisymm (Submodule.annihilator_mono fun x hx ↦ Submodule.subset_span hx) ?_
  intro a ha
  rw [Submodule.mem_annihilator]
  intro x hx
  rw [Submodule.restrictScalars_mem] at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.mem_annihilator.mp ha y hy
  | zero => exact smul_zero a
  | add y z _ _ hy hz => rw [smul_add, hy, hz, add_zero]
  | smul r y _ hy =>
    rw [← algebraMap_smul R a (r • y), smul_smul, Algebra.commutes, ← smul_smul,
      algebraMap_smul, hy, smul_zero]

/-- If a set $`s \subseteq A` annihilates an {lean}`A`-submodule {lean}`N`, then it also annihilates
the {lean}`R`-span of {lean}`N` in any scalar tower $`A \to R \to M`. -/
theorem Module.IsTorsionBySet.span {A R M : Type*} [CommSemiring A] [Semiring R] [Algebra A R]
    [AddCommMonoid M] [Module A M] [Module R M] [IsScalarTower A R M]
    (N : Submodule A M) {s : Set A} (hs : Module.IsTorsionBySet A N s) :
    Module.IsTorsionBySet A (Submodule.span R (N : Set M)) s := by
  rw [Module.isTorsionBySet_iff_subset_annihilator] at hs ⊢
  intro a ha
  have ha' : a ∈ ((Submodule.span R (N : Set M)).restrictScalars A).annihilator := by
    rw [Submodule.annihilator_restrictScalars_span]
    exact hs ha
  rw [SetLike.mem_coe, Module.mem_annihilator]
  rintro ⟨x, hx⟩
  exact Subtype.ext (Submodule.mem_annihilator.mp ha' x hx)

/-- Consecutive scalar towers $`R \to S \to N` and $`S \to K \to N` with {lean}`S` a monoid and
{lean}`K` a commutative monoid induce {lean}`SMulCommClass R K N`. -/
theorem SMulCommClass.of_isScalarTower_of_isScalarTower {R : Type*} (S : Type*) {K N : Type*}
    [SMul R S] [SMul S K] [Monoid S] [CommMonoid K] [SMul R N] [MulAction S N] [MulAction K N]
    [IsScalarTower R S N] [IsScalarTower S K N] :
    SMulCommClass R K N where
  smul_comm r k n := by
    rw [← one_smul S (k • n), ← smul_assoc, ← one_smul K (k • n), ← smul_assoc, smul_comm,
      smul_assoc, one_smul, smul_assoc, one_smul]

/-- Scaling an equation {lean}`r ^ j • z = algebraMap A B a + r ^ (j + m) • w` in a scalar tower
$`S \to A \to B` up to any exponent $`k \ge j`. -/
theorem IsScalarTower.pow_smul_eq_algebraMap_add_of_le {S A B : Type*} [CommSemiring S]
    [CommSemiring A] [Semiring B] [Algebra S A] [Algebra S B] [Algebra A B] [IsScalarTower S A B]
    {r : S} {z w : B} {a : A} {j k m : ℕ} (hj : j ≤ k)
    (hz : r ^ j • z = algebraMap A B a + r ^ (j + m) • w) :
    r ^ k • z = algebraMap A B (r ^ (k - j) • a) + r ^ (k + m) • w := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
  have hmap : algebraMap A B (r ^ d • a) = r ^ d • algebraMap A B a :=
    map_smul (IsScalarTower.toAlgHom S A B) (r ^ d) a
  simp only [add_tsub_cancel_left, hmap, pow_add, mul_comm (r ^ j), mul_smul, hz, smul_add,
    add_assoc]
