/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Shrink
public import Mathlib.RingTheory.Smooth.NoetherianDescent
import Mathlib.RingTheory.Smooth.Flat
import scripts.DocRoles

set_option doc.verso true

/-!
# Finite étale algebras have models of finite type

Mathlib's {name}`Algebra.Etale.exists_subalgebra_fg` shows that an étale $`A`-algebra $`B` is the
base change $`A \otimes_{A_0} B_0` of an étale algebra $`B_0` over an $`R`-subalgebra $`A_0` of $`A`
of finite type. This file shows that when $`B` is moreover finite over $`A`, the model can be chosen
finite étale.

Starting from an étale model $`B_0` over $`A_0`, the images $`1 \otimes y` of finitely many
generators $`y` of $`B_0` are integral over $`A`, so they satisfy monic equations over $`A`.
Adjoining the finitely many coefficients of these equations to $`A_0` gives a larger subalgebra
$`A_1` of finite type, and the equations already hold in $`A_1 \otimes_{A_0} B_0`: since $`B_0` is
flat over $`A_0`, the map $`A_1 \otimes_{A_0} B_0 \to A \otimes_{A_0} B_0` is injective. Hence
$`A_1 \otimes_{A_0} B_0` is a finite étale model of $`B`.

These models reduce statements about finite étale algebras over arbitrary rings to statements
over rings of finite type over $`R`, for example their descent along directed colimits of rings.

## Main results

* {forward}`Algebra.Etale.exists_subalgebra_fg_of_finite`: a finite étale $`A`-algebra is the base
  change of a finite étale algebra over an $`R`-subalgebra of $`A` of finite type.
* {forward}`TauCeti.Algebra.exists_etale_finite_algEquiv_tensorProduct_of_factorization`: descent
  through any family of ring maps through which maps from finitely presented rings factor.

## References

* [Stacks Project, Lemma 10.143.3 (8)](https://stacks.math.columbia.edu/tag/00U2) for the étale
  case.
-/

public section

universe w v u

open TensorProduct Polynomial

namespace Algebra.Etale

variable (R : Type*) [CommRing R] (A : Type u) (B : Type*) [CommRing A] [Algebra R A]
  [CommRing B] [Algebra A B]

/-- Let {lean}`A` be an {lean}`R`-algebra. If {lean}`B` is a finite étale {lean}`A`-algebra, there
exists an {lean}`R`-subalgebra of finite type $`A_0` of {lean}`A` and a finite étale $`A_0`-algebra
$`B_0` such that $`B \simeq_{A\text{-alg}} A \otimes_{A_0} B_0`. -/
theorem exists_subalgebra_fg_of_finite [Etale A B] [Module.Finite A B] :
    ∃ (A₀ : Subalgebra R A) (B₀ : Type u) (_ : CommRing B₀) (_ : Algebra A₀ B₀),
      A₀.FG ∧ Etale A₀ B₀ ∧ Module.Finite A₀ B₀ ∧ Nonempty (B ≃ₐ[A] A ⊗[A₀] B₀) := by
  classical
  obtain ⟨A₀, B₀, _, _, hA₀, _, ⟨e⟩⟩ := exists_subalgebra_fg R A B
  obtain ⟨t, ht⟩ := (FiniteType.out : (⊤ : Subalgebra A₀ B₀).FG)
  -- The images of the generators of `B₀` are integral over `A`.
  have : Module.Finite A (A ⊗[A₀] B₀) := .equiv e.toLinearEquiv
  choose p hpm hp using fun y : t ↦ IsIntegral.isIntegral (R := A) ((1 : A) ⊗ₜ[A₀] (y : B₀))
  -- Adjoin the coefficients of their equations to `A₀`.
  let A₁ : Subalgebra R A := A₀ ⊔ adjoin R (Finset.univ.biUnion fun y ↦ (p y).coeffs : Set A)
  have hle : A₀ ≤ A₁ := le_sup_left
  let : Algebra A₀ A₁ := (Subalgebra.inclusion hle).toAlgebra
  have : IsScalarTower A₀ A₁ A := .of_algebraMap_eq fun _ ↦ rfl
  -- Each equation lifts to a monic polynomial over `A₁`.
  have hq (y : t) : ∃ q : A₁[X], q.map (algebraMap A₁ A) = p y ∧ q.Monic := by
    refine (lifts_and_natDegree_eq_and_monic ((lifts_iff_coeff_lifts _).2 fun n ↦ ?_)
      (hpm y)).imp fun _ h ↦ ⟨h.1, h.2.2⟩
    by_cases hn : (p y).coeff n = 0
    · exact ⟨0, by simp [hn]⟩
    refine ⟨⟨_, le_sup_right (a := A₀) (subset_adjoin ?_)⟩, rfl⟩
    exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨y, Finset.mem_univ _, coeff_mem_coeffs hn⟩)
  choose q hqp hqm using hq
  -- Since `B₀` is flat over `A₀`, the equations already hold over `A₁`.
  let Φ := Algebra.TensorProduct.map (ofId A₁ A) (.id A₀ B₀)
  have hΦ₁ (a : A₁) (b : B₀) : Φ (a ⊗ₜ b) = (a : A) ⊗ₜ b := Algebra.TensorProduct.map_tmul ..
  -- As an `A₀`-linear map, `Φ` is by definition `rTensor B₀` of the inclusion `A₁ → A`.
  have hΦ : Function.Injective Φ :=
    Module.Flat.rTensor_preserves_injective_linearMap (M := B₀)
      ((ofId A₁ A).toLinearMap.restrictScalars A₀) Subtype.val_injective
  have hint (y : t) : IsIntegral A₁ ((1 : A₁) ⊗ₜ[A₀] (y : B₀)) := by
    refine ⟨q y, hqm y, hΦ ?_⟩
    rw [← aeval_def, ← aeval_algHom_apply, hΦ₁]
    simpa [← aeval_def, ← hqp] using hp y
  have : Module.Finite A₁ (A₁ ⊗[A₀] B₀) := by
    refine ⟨?_⟩
    rw [← Algebra.top_toSubmodule, ← TensorProduct.adjoin_one_tmul_image_eq_top (A := A₁) _ ht]
    exact fg_adjoin_of_finite (t.finite_toSet.image _) (by simpa using fun y hy ↦ hint ⟨y, hy⟩)
  exact ⟨A₁, A₁ ⊗[A₀] B₀, inferInstance, inferInstance,
    hA₀.sup (Subalgebra.fg_adjoin_finset _), inferInstance, inferInstance,
    ⟨e.trans (TensorProduct.cancelBaseChange A₀ A₁ A A B₀).symm⟩⟩

end Algebra.Etale

namespace TauCeti.Algebra

/-- If every map from a finitely presented $`\mathbb{Z}`-algebra into {lean}`S` factors through some
$`\psi(i)`, a ring homomorphism from $`A(i)` to {lean}`S`, every finite étale {lean}`S`-algebra is
the base change of a finite étale $`A(i)`-algebra. The model lies in the universe of the stage
rings, even when {lean}`S` is larger. -/
theorem exists_etale_finite_algEquiv_tensorProduct_of_factorization
    {S : Type u} [CommRing S] {ι : Type w} (A : ι → Type v) [∀ i, CommRing (A i)]
    (ψ : ∀ i, A i →+* S)
    (h : ∀ (P : Type u) [CommRing P] [Algebra.FinitePresentation ℤ P] (g : P →+* S),
      ∃ i, ∃ φ : P →+* A i, (ψ i).comp φ = g)
    (B : Type*) [CommRing B] [Algebra S B] [Algebra.Etale S B] [Module.Finite S B] :
    ∃ i, ∃ (Bᵢ : Type v) (_ : CommRing Bᵢ) (_ : Algebra (A i) Bᵢ),
      Algebra.Etale (A i) Bᵢ ∧ Module.Finite (A i) Bᵢ ∧
      letI := (ψ i).toAlgebra
      Nonempty (B ≃ₐ[S] S ⊗[A i] Bᵢ) := by
  obtain ⟨S₀, B₀, _, _, hS₀, _, _, ⟨e⟩⟩ :=
    Algebra.Etale.exists_subalgebra_fg_of_finite ℤ S B
  have : Algebra.FinitePresentation ℤ S₀ :=
    Algebra.FinitePresentation.of_finiteType.mp (Subalgebra.fg_iff_finiteType S₀ |>.mp hS₀)
  obtain ⟨i, φ, hφ⟩ := h S₀ (algebraMap S₀ S)
  let := (ψ i).toAlgebra
  let : Algebra S₀ (A i) := φ.toAlgebra
  have : IsScalarTower S₀ (A i) S := .of_algebraMap_eq fun x ↦ congr($hφ x).symm
  -- Finiteness keeps the stage model small even if the intermediate subring is larger.
  have : Small.{v} (A i ⊗[S₀] B₀) := Module.Finite.small (A i) _
  let e' := Shrink.algEquiv (A i) (A i ⊗[S₀] B₀)
  exact ⟨i, Shrink.{v} (A i ⊗[S₀] B₀), inferInstance, inferInstance, .of_equiv e'.symm,
    .equiv e'.symm.toLinearEquiv,
    ⟨e.trans <| (Algebra.TensorProduct.cancelBaseChange S₀ (A i) S S B₀).symm.trans <|
      Algebra.TensorProduct.congr .refl e'.symm⟩⟩

end TauCeti.Algebra
