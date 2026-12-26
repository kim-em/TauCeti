/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DualNumber
public import TauCeti.RingTheory.TotallySplit
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import TauCeti.RingTheory.Derivation.TrivSqZeroExt
import TauCeti.RingTheory.FiniteType.PointSeparation
import scripts.DocRoles

set_option doc.verso true

/-!
# The dual-number criterion for unramified algebras over an algebraically closed field

A point of a $`k`-algebra $`A` with values in the dual numbers $`k[\varepsilon]` is _constant_ if it
is the composite of its base point $`A \to k[\varepsilon] \to k` with the inclusion
$`k \to k[\varepsilon]`. Over an algebraically closed field $`k`, a $`k`-algebra of finite type all
of whose $`k[\varepsilon]`-points are constant is formally unramified, hence a finite product of
copies of $`k`.

The relative criterion compares two $`k[\varepsilon]`-points of a finite-type $`k`-algebra $`B` that
reduce to the same $`k`-point $`x` and agree on the base algebra $`A`. If $`\Omega[B/A]` were
nonzero, it would surject onto a nonzero cyclic $`B`-module $`B / I`. By the Nullstellensatz some
$`k`-point $`x` kills $`I`, and the composite $`\Omega[B/A] \to B / I \to k` is a nonzero
$`B`-linear map. Its composite with the universal derivation gives a nonzero $`A`-derivation
$`B \to k`, so the dual-number lifts $`x + \varepsilon D` and $`x` are distinct. The absolute
criterion is the case $`A = k`.

Conversely, every $`R`-algebra map from a formally unramified $`R`-algebra into a trivial
square-zero extension {forward_lean}`TrivSqZeroExt R M` (for instance $`R[\varepsilon]`) is
constant, because the kernel of {forward_lean}`TrivSqZeroExt R M → R` has square zero.

Once $`A` is formally unramified, Mathlib's structure theory over a separably closed field gives
{name}`Algebra.IsFiniteSplit` for $`k` and $`A`: $`A` is isomorphic to {forward_lean}`Fin n → k`.
Consequently $`A` is finite and reduced, it has finitely many $`k`-points ({name}`Finite.algHom`),
evaluation at them is an isomorphism onto the functions from the set of $`k`-algebra homomorphisms
from $`A` to $`k` into $`k` ({name}`Algebra.IsFiniteSplit.pi_id_bijective`), and every $`k`-algebra
map from $`A` into a field over $`k` factors through one of them
({name}`AlgHom.exists_eq_ofId_comp_of_isFiniteSplit`).

## Main results

* {forward}`AlgHom.eq_ofId_comp_fstHom_comp_of_formallyUnramified`: every $`R`-algebra map from a
  formally unramified $`R`-algebra into a trivial square-zero extension of $`R` is constant.
* {forward}`TauCeti.formallyUnramified_of_forall_dualNumber`: a finite-type algebra over an
  algebraically closed field whose $`k[\varepsilon]`-points are all constant is formally unramified.
* {forward}`TauCeti.formallyUnramified_iff_forall_dualNumber`: the two statements combined, over an
  algebraically closed field and for an algebra of finite type.
* {forward}`TauCeti.isFiniteSplit_of_forall_dualNumber`: such an algebra is a finite product of
  copies of $`k`.
* {forward}`Algebra.FormallyUnramified.of_injective_tangent`: the relative test compares dual-number
  points with the same reduction and the same restriction to the base algebra.

## References

* The Stacks Project, Tag 00UM (formally unramified ring maps; $`\Omega = 0`).
* Corresponding statements in a formal proof: the folder grh of
  https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207,
  Lib/Cohomology/Hodge/FixedPointFormula (the source's declaration New.Variety.ConstIfCoincident,
  [New.Variety.exists\_isCoincidenceSet][FixedPointFormula-110]).

[FixedPointFormula-110]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Cohomology/Hodge/FixedPointFormula.lean#L110
-/

public section

open TrivSqZeroExt

open Algebra

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- *Maps into a trivial square-zero extension of the base are constant on a formally unramified
algebra.* Let {lean}`A` be a formally unramified {lean}`R`-algebra and {lean}`M` an
{lean}`R`-module. Every {lean}`R`-algebra map {lean}`ψ : A → TrivSqZeroExt R M` (for instance
$`\psi : A \to R[\varepsilon]`, where $`M = R`) is the composite of its base point
{lean}`fst ∘ ψ : A → R` with the inclusion {lean}`R → TrivSqZeroExt R M`: the kernel of {name}`fst`
has square zero. -/
theorem AlgHom.eq_ofId_comp_fstHom_comp_of_formallyUnramified [FormallyUnramified R A]
    {M : Type*} [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M]
    (ψ : A →ₐ[R] TrivSqZeroExt R M) :
    ψ = (ofId R (TrivSqZeroExt R M)).comp ((fstHom R R M).comp ψ) :=
  FormallyUnramified.lift_unique' (fstHom R R M) ⟨2, kerIdeal_sq R M⟩ _ _ (by ext; simp)

namespace Algebra.FormallyUnramified

/-- A map into a finite-type algebra over an algebraically closed field is formally unramified
if dual-number points agreeing on their reduction and on the base algebra are equal. -/
theorem of_injective_tangent {k B : Type*} [Field k] [IsAlgClosed k] [CommRing B]
    [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
    [FiniteType k B]
    (h : ∀ ψ φ : B →ₐ[k] DualNumber k, (fstHom k k k).comp ψ = (fstHom k k k).comp φ →
      ψ.comp (IsScalarTower.toAlgHom k A B) = φ.comp (IsScalarTower.toAlgHom k A B) →
      ψ = φ) : FormallyUnramified A B := by
  have := Algebra.FiniteType.of_restrictScalars_finiteType k A B
  refine ⟨not_nontrivial_iff_subsingleton.mp fun _ ↦ ?_⟩
  obtain ⟨I, f, hI, hf⟩ := Module.exists_surjective_quotient_of_finite B Ω[B⁄A]
  have h1 : (1 : B) ∉ I.radical := fun h1 ↦
    hI (I.radical_eq_top.mp ((Ideal.eq_top_iff_one _).mpr h1))
  obtain ⟨x, hIx, -⟩ := TauCeti.exists_algHom_apply_ne_zero_of_notMem_radical
    (k := k) (K := k) I h1
  let : Algebra B k := x.toAlgebra
  let : Algebra A k := ((algebraMap B k).comp (algebraMap A B)).toAlgebra
  have : IsScalarTower k B k := .of_algHom x
  have : IsScalarTower A B k := .of_algebraMap_eq' rfl
  have : IsScalarTower k A k := IsScalarTower.to₁₂₄ k A B k
  have hker (b : B) (hb : b ∈ I) : ofId B k b = 0 := by
    simpa [RingHom.algebraMap_toAlgebra] using RingHom.mem_ker.mp (hIx hb)
  let g : B ⧸ I →ₗ[B] k := (Ideal.Quotient.liftₐ I (ofId B k) hker).toLinearMap
  let equiv := TauCeti.derivationToTrivSqZeroExtEquivLift A B k (M := k)
  let D := (g ∘ₗ f).compDer (KaehlerDifferential.D A B)
  have heq : (equiv D).val.restrictScalars k = (equiv 0).val.restrictScalars k := by
    apply h
    · ext b
      simp [equiv]
    · apply AlgHom.ext
      intro a
      simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, IsScalarTower.coe_toAlgHom']
      rw [(equiv D).val.commutes, (equiv 0).val.commutes]
  have hD : D = 0 := equiv.injective (Subtype.ext (AlgHom.restrictScalars_injective k heq))
  obtain ⟨ω, hω⟩ := hf 1
  have : g ∘ₗ f = 0 := Derivation.liftKaehlerDifferential_unique _ _ (by
    ext b
    exact DFunLike.congr_fun hD b)
  have hv := DFunLike.congr_fun this ω
  simp [g, hω] at hv

end Algebra.FormallyUnramified

namespace TauCeti

variable {k : Type*} [Field k]

/-- *The dual-number criterion.* Let {lean}`k` be algebraically closed and {lean}`A` a
{lean}`k`-algebra of finite type. If every {lean}`k`-algebra map $`\psi : A \to k[\varepsilon]` is
constant, that is, equals its base point $`A \to k` followed by $`k \to k[\varepsilon]`, then
{lean}`A` is formally unramified over {lean}`k`. -/
theorem formallyUnramified_of_forall_dualNumber [IsAlgClosed k] [Algebra k A] [FiniteType k A]
    (h : ∀ ψ : A →ₐ[k] DualNumber k, ψ = (ofId k (DualNumber k)).comp ((fstHom k k k).comp ψ)) :
    FormallyUnramified k A := by
  apply Algebra.FormallyUnramified.of_injective_tangent (k := k)
  intro ψ φ heq _
  calc
    ψ = (ofId k (DualNumber k)).comp ((fstHom k k k).comp ψ) := h ψ
    _ = (ofId k (DualNumber k)).comp ((fstHom k k k).comp φ) := by rw [heq]
    _ = φ := (h φ).symm

/-- *The dual-number criterion, as an equivalence.* A finite-type algebra over an algebraically
closed field {lean}`k` is formally unramified if and only if all its $`k[\varepsilon]`-points are
constant. -/
theorem formallyUnramified_iff_forall_dualNumber [IsAlgClosed k] [Algebra k A] [FiniteType k A] :
    FormallyUnramified k A ↔
      ∀ ψ : A →ₐ[k] DualNumber k, ψ = (ofId k (DualNumber k)).comp ((fstHom k k k).comp ψ) :=
  ⟨fun _ ↦ AlgHom.eq_ofId_comp_fstHom_comp_of_formallyUnramified,
    formallyUnramified_of_forall_dualNumber⟩

/-- *An algebra with only constant dual-number points is a product of copies of the field.* Let
{lean}`k` be algebraically closed and {lean}`A` a {lean}`k`-algebra of finite type all of whose
$`k[\varepsilon]`-points are constant. Then {lean}`A` is isomorphic to {forward_lean}`Fin n → k` for
some $`n`; in particular {lean}`A` is finite and reduced, has finitely many {lean}`k`-points, and
every {lean}`k`-algebra map from {lean}`A` into a field over {lean}`k` factors through one of them
({name}`AlgHom.exists_eq_ofId_comp_of_isFiniteSplit`). -/
theorem isFiniteSplit_of_forall_dualNumber [IsAlgClosed k] [Algebra k A] [FiniteType k A]
    (h : ∀ ψ : A →ₐ[k] DualNumber k, ψ = (ofId k (DualNumber k)).comp ((fstHom k k k).comp ψ)) :
    IsFiniteSplit k A :=
  have := formallyUnramified_of_forall_dualNumber h
  have := FormallyEtale.of_formallyUnramified_of_field k A
  inferInstance

end TauCeti
