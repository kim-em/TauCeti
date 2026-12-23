/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineSpace.Linear
public import TauCeti.RingTheory.NoetherNormalization
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import TauCeti.RingTheory.MvPolynomial.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Geometric linear Noether normalization

Combining {name}`AlgebraicGeometry.AffineSpace.linearMap` and
{name}`AlgebraicGeometry.AffineSpace.homOfAlgebra` with
{name}`TauCeti.exists_linear_normalization_of_finite` yields the geometric forms of linear Noether
normalization:

* For any nontrivial $`k`-algebra $`A` over an infinite field $`k` and any finite family
  $`x : n \to A` such that {name}`MvPolynomial.aeval` of $`x` is module-finite, there exist
  $`d \le \operatorname{card}(n)` and a matrix
  $`C \in \operatorname{Matrix}(\operatorname{ULift}(\operatorname{Fin}(d)), n, k)` such that the
  composite morphism
  $`\operatorname{Spec}(A) \longrightarrow \mathbb{A}(\operatorname{ULift}(\operatorname{Fin}(d)); \operatorname{Spec}(k))`
  of $`\operatorname{homOfAlgebra}(k, x)` with the $`k`-linear map defined by $`C` is finite and
  surjective, with $`\operatorname{ringKrullDim}(A) = d`
  ({forward}`AlgebraicGeometry.AffineSpace.exists_linear_normalization_of_finite`).
* When $`x` generates $`A` as a $`k`-algebra, $`\operatorname{homOfAlgebra}(k, x)` is moreover a
  closed immersion $`\operatorname{Spec}(A) \longrightarrow \mathbb{A}(n; \operatorname{Spec}(k))`
  ({forward}`AlgebraicGeometry.AffineSpace.exists_linear_normalization`).
* For any nonempty scheme $`Z` equipped with a finite morphism
  $`\iota : Z \longrightarrow \mathbb{A}(n; \operatorname{Spec}(k))` over an infinite field $`k`
  with $`n` finite, there exist $`d \le \operatorname{card}(n)` and
  $`C \in \operatorname{Matrix}(\operatorname{ULift}(\operatorname{Fin}(d)), n, k)` whose induced
  linear projection composes with $`\iota` to a finite surjective morphism onto
  $`\mathbb{A}(\operatorname{ULift}(\operatorname{Fin}(d)); \operatorname{Spec}(k))` with finite
  fibers and $`\operatorname{topologicalKrullDim}(Z) = d`
  ({forward}`AlgebraicGeometry.AffineSpace.exists_linear_normalization_of_isFinite`).

## Main results

* {forward}`AlgebraicGeometry.AffineSpace.exists_linear_normalization_of_finite`: geometric linear
  Noether normalization for $`\operatorname{Spec}(A)` given coordinates $`x : n \to A` with
  {name}`MvPolynomial.aeval` of $`x` module-finite.
* {forward}`AlgebraicGeometry.AffineSpace.exists_linear_normalization`: geometric linear Noether
  normalization for $`\operatorname{Spec}(A)` given algebra generators $`x : n \to A` over an
  infinite field $`k`.
* {forward}`AlgebraicGeometry.AffineSpace.exists_linear_normalization_of_isFinite`: geometric linear
  Noether normalization for an arbitrary nonempty scheme $`Z` finite over
  $`\mathbb{A}(n; \operatorname{Spec}(k))` (in particular, any nonempty closed subscheme).

## References

* J. S. Milne, _Algebraic Geometry_, Theorem 2.45 (pp. 55–56).
* [Stacks Project, Tag 00OY](https://stacks.math.columbia.edu/tag/00OY)
-/

public section

open CategoryTheory MvPolynomial

namespace AlgebraicGeometry.AffineSpace

universe u

/-- *Geometric linear Noether normalization (module-finite form).* Let {lean}`k` be an infinite
field, {lean}`A` be a nontrivial {lean}`k`-algebra, and $`x : n \to A` be a finite family of
elements making {lean}`A` module-finite over {lean}`MvPolynomial n k`. Then there exist
$`d \le \operatorname{card}(n)` and a matrix
$`C \in \operatorname{Matrix}(\operatorname{ULift}(\operatorname{Fin}(d)), n, k)` such that the
composite morphism
$`\pi : \operatorname{Spec}(A) \longrightarrow \mathbb{A}(\operatorname{ULift}(\operatorname{Fin}(d)); \operatorname{Spec}(k))`
of {lean}`homOfAlgebra k x` with the linear map defined by {name}`C` is finite, surjective, and has
finite fibers, and $`\operatorname{ringKrullDim}(A) = d`. -/
theorem exists_linear_normalization_of_finite {k A : Type u} [Field k] [Infinite k] [CommRing A]
    [Nontrivial A] [Algebra k A] {n : Type u} [Fintype n] (x : n → A)
    (hx : (MvPolynomial.aeval (R := k) x).Finite) :
    ∃ (d : ℕ) (_ : d ≤ Fintype.card n) (C : Matrix (ULift.{u} (Fin d)) n k),
      let π := homOfAlgebra k x ≫
        linearMap (Spec (.of k)) (C.map (Scheme.ΓSpecIso (.of k)).inv)
      IsFinite π ∧ Surjective π ∧ (∀ q, (π ⁻¹' {q}).Finite) ∧ ringKrullDim A = d := by
  obtain ⟨d, hd, C₀, hy_ind, hy_fin, hdim⟩ :=
    TauCeti.exists_linear_normalization_of_finite x hx
  let C : Matrix (ULift.{u} (Fin d)) n k := C₀.submatrix ULift.down id
  let y : Fin d → A := fun i ↦ ∑ j, C₀ i j • x j
  have hπ : homOfAlgebra k x ≫
      linearMap (Spec (.of k)) (C.map (Scheme.ΓSpecIso (.of k)).inv) =
      homOfAlgebra k (y ∘ ULift.down) :=
    (homOfAlgebra_linearMap x C).trans <|
      congrArg (homOfAlgebra k) <| funext fun i ↦ by simp [C, y]
  have hy_ind' : AlgebraicIndependent k (y ∘ ULift.down : ULift.{u} (Fin d) → A) :=
    (algebraicIndependent_equiv Equiv.ulift).mpr hy_ind
  have hy_fin' : (MvPolynomial.aeval (R := k) (y ∘ ULift.down : ULift.{u} (Fin d) → A)).Finite :=
    hy_fin.aeval_comp_of_surjective Equiv.ulift.surjective
  have hfin : IsFinite (homOfAlgebra k (y ∘ ULift.down)) :=
    isFinite_homOfAlgebra_iff.mpr hy_fin'
  refine ⟨d, hd, C, ?_⟩
  dsimp only
  rw [hπ]
  exact ⟨hfin, surjective_homOfAlgebra hy_ind' hy_fin'.to_isIntegral,
    (homOfAlgebra k (y ∘ ULift.down)).finite_preimage_singleton, hdim⟩

/-- *Geometric linear Noether normalization.* Let {lean}`k` be an infinite field and {lean}`A` be a
nontrivial {lean}`k`-algebra generated by a finite family $`x : n \to A`. Then
{lean}`homOfAlgebra k x` is a closed immersion {lean}`Spec (.of A) ⟶ 𝔸(n; Spec (.of k))`, and there
exist $`d \le \operatorname{card}(n)` and a matrix
$`C \in \operatorname{Matrix}(\operatorname{ULift}(\operatorname{Fin}(d)), n, k)` such that the
restricted linear projection
$`\pi : \operatorname{Spec}(A) \longrightarrow \mathbb{A}(\operatorname{ULift}(\operatorname{Fin}(d)); \operatorname{Spec}(k))`
is finite, surjective, and has finite fibers, with $`\operatorname{ringKrullDim}(A) = d`. -/
theorem exists_linear_normalization {k A : Type u} [Field k] [Infinite k] [CommRing A]
    [Nontrivial A] [Algebra k A] {n : Type u} [Fintype n] (x : n → A)
    (hx : Algebra.adjoin k (Set.range x) = ⊤) :
    IsClosedImmersion (homOfAlgebra k x) ∧
      ∃ (d : ℕ) (_ : d ≤ Fintype.card n) (C : Matrix (ULift.{u} (Fin d)) n k),
        let π := homOfAlgebra k x ≫
          linearMap (Spec (.of k)) (C.map (Scheme.ΓSpecIso (.of k)).inv)
        IsFinite π ∧ Surjective π ∧ (∀ q, (π ⁻¹' {q}).Finite) ∧ ringKrullDim A = d := by
  have hsurj : Function.Surjective (MvPolynomial.aeval (R := k) x) := by
    rw [← AlgHom.range_eq_top, ← Algebra.adjoin_range_eq_range_aeval, hx]
  exact ⟨isClosedImmersion_homOfAlgebra_iff.mpr hx,
    exists_linear_normalization_of_finite x (AlgHom.Finite.of_surjective _ hsurj)⟩

/-- *Geometric linear Noether normalization for a scheme finite over affine space.* Let {lean}`Z` be
a nonempty scheme equipped with a finite morphism {lean}`ι : Z ⟶ 𝔸(n; Spec (.of k))` over an
infinite field {lean}`k` (for instance, a closed immersion), with {lean}`n` finite. Then there exist
$`d \le \operatorname{card}(n)` and a matrix
$`C \in \operatorname{Matrix}(\operatorname{ULift}(\operatorname{Fin}(d)), n, k)` such that
{lean}`ι` composed with the linear projection {name}`linearMap` defined by {name}`C` is finite,
surjective, and has finite fibers onto
$`\mathbb{A}(\operatorname{ULift}(\operatorname{Fin}(d)); \operatorname{Spec}(k))`, and
$`\operatorname{topologicalKrullDim}(Z) = d`. -/
theorem exists_linear_normalization_of_isFinite {k : Type u} [Field k] [Infinite k]
    {n : Type u} [Fintype n] {Z : Scheme.{u}} [Nonempty Z] (ι : Z ⟶ 𝔸(n; Spec (.of k)))
    [IsFinite ι] :
    ∃ (d : ℕ) (_ : d ≤ Fintype.card n) (C : Matrix (ULift.{u} (Fin d)) n k),
      let π := ι ≫ linearMap (Spec (.of k)) (C.map (Scheme.ΓSpecIso (.of k)).inv)
      IsFinite π ∧ Surjective π ∧ (∀ q, (π ⁻¹' {q}).Finite) ∧
        topologicalKrullDim Z = (d : WithBot ℕ∞) := by
  have : IsAffine Z := isAffine_of_isAffineHom ι
  have : Nontrivial Γ(Z, ⊤) := Z.component_nontrivial ⊤
  obtain ⟨_, x, hι⟩ := exists_eq_isoSpec_hom_comp_homOfAlgebra ι
  have hx_fin : (MvPolynomial.aeval (R := k) x).Finite := by
    have hhom : homOfAlgebra k x = Z.isoSpec.inv ≫ ι := by simp [hι]
    rw [← isFinite_homOfAlgebra_iff, hhom]
    infer_instance
  obtain ⟨d, hd, C, hfin, hsurj, -, hdim⟩ := exists_linear_normalization_of_finite x hx_fin
  refine ⟨d, hd, C, ?_⟩
  dsimp only
  have hπ : ι ≫ linearMap (Spec (.of k)) (C.map (Scheme.ΓSpecIso (.of k)).inv) =
      Z.isoSpec.hom ≫ (homOfAlgebra k x ≫
        linearMap (Spec (.of k)) (C.map (Scheme.ΓSpecIso (.of k)).inv)) := by
    rw [hι, Category.assoc]
  rw [hπ]
  refine ⟨inferInstance, inferInstance,
    (Z.isoSpec.hom ≫ (homOfAlgebra k x ≫
      linearMap (Spec (.of k)) (C.map (Scheme.ΓSpecIso (.of k)).inv))).finite_preimage_singleton,
    ?_⟩
  exact Z.isoSpec.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq.trans
    ((TauCeti.AlgebraicGeometry.topologicalKrullDim_Spec Γ(Z, ⊤)).trans hdim)

end AlgebraicGeometry.AffineSpace
