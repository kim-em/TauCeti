/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Derivation.Localization
public import TauCeti.RingTheory.Kaehler.Conormal
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.LocalProperties.Projective
import scripts.DocRoles

set_option doc.verso true

/-!
# Lifting local residue functionals to global derivations

Let $`A` be a local localization of a $`k`-algebra $`R` at a submonoid $`S`, with residue field
$`\kappa`. When $`\Omega_{R/k}` is finitely generated and projective over $`R`, $`\Omega_{A/k}` is
projective over $`A` by {name}`Module.projective_of_isLocalizedModule` applied to
{name}`KaehlerDifferential.map`. Any $`\kappa`-linear functional $`\varphi` from
$`\kappa \otimes_A \Omega_{A/k}` to $`\kappa` lifts to an $`A`-linear map from $`\Omega_{A/k}` to
$`A`, hence to a $`k`-derivation $`D` of $`A`; applying
{name}`Derivation.exists_extendOfIsLocalization_eq_smul` produces $`s \in S` and a global
$`k`-derivation $`\delta` of $`R` whose extension to $`A` equals
$`\operatorname{algebraMap}_{R,A}(s) \cdot D`, and therefore agrees modulo $`\mathfrak{m}_A` with
$`s \cdot \varphi \circ (1 \otimes d)`.

When $`\kappa` is formally smooth over $`k`, the tensors $`1 \otimes d(t j)` of a minimal generating
set $`t` of $`\mathfrak{m}_A` are $`\kappa`-linearly independent
({name}`KaehlerDifferential.linearIndependent_tmul_D`). Dualizing produces, for each coordinate
$`i`, a global derivation $`\delta` and denominator $`s \in S` sending $`t(j)` to
$`s \cdot \delta_{ij}` modulo $`\mathfrak{m}_A`.

## Main results

* {forward}`TauCeti.exists_derivation_residue_eq`: lifts a $`\kappa`-linear functional on
  $`\kappa \otimes_A \Omega_{A/k}` to a global derivation of $`R` up to a unit denominator
  $`s \in S`;
* {forward}`TauCeti.exists_dual_derivation`: constructs global derivations dual modulo
  $`\mathfrak{m}_A` to a minimal generating set of $`\mathfrak{m}_A`.
-/

public section

open IsLocalRing KaehlerDifferential TensorProduct

namespace TauCeti

/-- Given a $`\kappa`-linear functional $`\varphi` from $`\kappa \otimes_A \Omega_{A/k}` to
$`\kappa` on a local localization {lean}`A` of a {lean}`k`-algebra {lean}`R` with finitely generated
projective {lean}`Ω[R⁄k]`, there exist $`s \in S` and a global {lean}`k`-derivation $`\delta` of
type {lean}`Derivation k R R` whose localization {lean}`D : Derivation k A A` satisfies
$`\operatorname{residue}_A(D(x)) = \operatorname{residue}_A(\operatorname{algebraMap}_{R,A}(s)) \cdot \varphi(1 \otimes d(x))`
for all $`x : A`. -/
theorem exists_derivation_residue_eq {k R A : Type*} [CommRing k] [CommRing R] [CommRing A]
    [Algebra k R] [Algebra R A] [Algebra k A] [IsScalarTower k R A]
    [Module.Projective R Ω[R⁄k]] [Module.Finite R Ω[R⁄k]]
    (S : Submonoid R) [IsLocalization S A] [IsLocalRing A]
    (φ : ResidueField A ⊗[A] Ω[A⁄k] →ₗ[ResidueField A] ResidueField A) :
    ∃ (s : S) (δ : Derivation k R R),
      ∀ x : A,
        residue A ((((Algebra.linearMap R A).compDer δ).extendOfIsLocalization S) x) =
          residue A (algebraMap R A s) *
            φ ((1 : ResidueField A) ⊗ₜ[A] KaehlerDifferential.D k A x) := by
  set κ := ResidueField A
  have : Module.FinitePresentation R Ω[R⁄k] := Module.finitePresentation_of_projective R Ω[R⁄k]
  have : Module.Projective A Ω[A⁄k] :=
    Module.projective_of_isLocalizedModule S (KaehlerDifferential.map k k R A)
  let ψ : Ω[A⁄k] →ₗ[A] κ := (φ.restrictScalars A).comp (TensorProduct.mk A κ Ω[A⁄k] 1)
  have hsurj : Function.Surjective (Algebra.linearMap A κ) := fun y ↦ by
    obtain ⟨a, rfl⟩ := residue_surjective (R := A) y
    exact ⟨a, by rw [Algebra.linearMap_apply, ResidueField.algebraMap_eq]⟩
  obtain ⟨fA, hfA⟩ := Module.projective_lifting_property (Algebra.linearMap A κ) ψ hsurj
  let D : Derivation k A A := fA.compDer (KaehlerDifferential.D k A)
  obtain ⟨s, δ, hδ⟩ := Derivation.exists_extendOfIsLocalization_eq_smul S D
  refine ⟨s, δ, fun x ↦ ?_⟩
  have hdx := congrArg (fun d : Derivation k A A ↦ residue A (d x)) hδ
  have hfAx : residue A (fA (KaehlerDifferential.D k A x)) =
      φ ((1 : κ) ⊗ₜ[A] KaehlerDifferential.D k A x) := by
    simpa [ψ, κ, ResidueField.algebraMap_eq] using
      LinearMap.congr_fun hfA (KaehlerDifferential.D k A x)
  simpa [D, Submonoid.smul_def, Algebra.smul_def, map_mul, hfAx] using hdx

/-- For a minimal system of generators {lean}`t : Fin r → A` of the maximal ideal of a local
localization {lean}`A` of {lean}`R` (with {lean}`Ω[R⁄k]` finite projective and $`\kappa` formally
smooth over {lean}`k`), each coordinate {lean}`i` admits a global derivation $`\delta` and a
denominator $`s \in S` such that the localization {name}`D` of $`\delta` sends $`t(j)` to
$`s \cdot \delta_{ij}` modulo $`\mathfrak{m}_A`. -/
theorem exists_dual_derivation {k R A : Type*} [CommRing k] [CommRing R] [CommRing A]
    [Algebra k R] [Algebra R A] [Algebra k A] [IsScalarTower k R A]
    [Module.Projective R Ω[R⁄k]] [Module.Finite R Ω[R⁄k]]
    (S : Submonoid R) [IsLocalization S A] [IsLocalRing A]
    [Algebra.FormallySmooth k (ResidueField A)]
    {r : ℕ} {t : Fin r → A} (ht : Ideal.span (Set.range t) = maximalIdeal A)
    (hr : (maximalIdeal A).spanFinrank = r) (i : Fin r) :
    ∃ (s : S) (δ : Derivation k R R),
      ∀ j : Fin r,
        residue A ((((Algebra.linearMap R A).compDer δ).extendOfIsLocalization S) (t j)) =
          if j = i then residue A (algebraMap R A s) else 0 := by
  classical
  let b := Module.Basis.span (linearIndependent_tmul_D (k := k) ht hr)
  obtain ⟨φ, hφ⟩ := (b.coord i).exists_extend
  obtain ⟨s, δ, hδ⟩ := exists_derivation_residue_eq (k := k) S φ
  refine ⟨s, δ, fun j ↦ ?_⟩
  have hbj : φ (b j) = if j = i then 1 else 0 := by
    have := LinearMap.congr_fun hφ (b j)
    simpa [Finsupp.single_apply, @eq_comm _ i] using this
  have hval : (b j : ResidueField A ⊗[A] Ω[A⁄k]) =
      (1 : ResidueField A) ⊗ₜ[A] KaehlerDifferential.D k A (t j) := by
    simp [b, Module.Basis.span_apply]
  rw [hδ (t j), ← hval, hbj]
  split_ifs <;> simp

end TauCeti
