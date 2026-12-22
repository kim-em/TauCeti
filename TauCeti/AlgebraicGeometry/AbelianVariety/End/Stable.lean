/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.End.TangentSpace
public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Equivariant
import TauCeti.AlgebraicGeometry.AbelianVariety.Simple
import TauCeti.LinearAlgebra.Dimension.DivisionRing
import scripts.DocRoles

set_option doc.verso true

/-!
# Abelian subvarieties stable under an action by endomorphisms

Let an $`R`-algebra $`E` act on an abelian variety $`A` through endomorphisms with coefficients in
$`R`, that is, through an $`R`-algebra homomorphism $`\iota` from $`E` to
$`R \otimes_{\mathbb{Z}} \operatorname{End}(A)`. A homomorphism $`f : B \longrightarrow A`,
typically the inclusion of an abelian subvariety, is stable under $`\iota` when every $`\iota x`
restricts along $`f`: some endomorphism $`\beta` of $`B` with coefficients in $`R` satisfies
$`f \circ \beta = \iota x \circ f`. For rational coefficients this is the classical condition with a
denominator: some nonzero integer $`n` makes $`n \cdot \iota x` an integral endomorphism $`a` of
$`A` with $`a \circ f = f \circ b` for an integral endomorphism $`b` of $`B`
({forward (full := TauCeti.AlgebraicGeometry.AbelianVariety.isStable_iff_exists_comp_eq)}`AbelianVariety.isStable_iff_exists_comp_eq`).
The excluded denominator $`n = 0` would make every homomorphism stable.

The main result is that a nonzero abelian subvariety stable under a division algebra of large degree
is the whole variety. Over a field $`K`, let $`\iota` be an action of a division $`K`-algebra $`E`
with coefficients in $`K`, and $`f : B \longrightarrow A` a closed immersion stable under $`\iota`.
The differential of $`f` is injective, and its image in $`T_0A` is invariant under the action of
$`E` on the tangent space, so $`[E : K]` divides $`\dim B`. If moreover $`\dim A \le [E : K]` and
$`B` has positive dimension, then $`\dim A \le [E : K] \le \dim B`, and since a proper closed
abelian subvariety has strictly smaller dimension, $`f` is an isomorphism. Over $`\mathbb{Q}` this
is the statement that a nonzero abelian subvariety of an abelian variety of
$`\operatorname{GL}_2(E)`-type stable under $`E` is the whole variety.

## Main declarations

* {forward (full := TauCeti.AlgebraicGeometry.AbelianVariety.IsStable)}`AbelianVariety.IsStable`:
  the homomorphism $`f : B \longrightarrow A` is stable under the action $`\iota`.
* {forward (full := TauCeti.AlgebraicGeometry.AbelianVariety.isStable_iff_exists_comp_eq)}`AbelianVariety.isStable_iff_exists_comp_eq`:
  for rational coefficients, stability is the integral condition with a common nonzero denominator.
* {forward (full := TauCeti.AlgebraicGeometry.AbelianVariety.IsStable.finrank_dvd_finrank_tangentSpace)}`AbelianVariety.IsStable.finrank_dvd_finrank_tangentSpace`:
  the degree of a division algebra under which a closed abelian subvariety $`B` is stable divides
  $`\dim B`.
* {forward (full := TauCeti.AlgebraicGeometry.AbelianVariety.IsStable.isIso)}`AbelianVariety.IsStable.isIso`:
  a closed abelian subvariety of positive dimension, stable under a division algebra of degree at
  least $`\dim A`, is all of $`A`.
* {forward (full := TauCeti.AlgebraicGeometry.AbelianVariety.IsStable.surjective)}`AbelianVariety.IsStable.surjective`:
  the same closed immersion is surjective.

## References

* K. A. Ribet, _Abelian varieties over $`\mathbb{Q}` and modular forms_, Algebra and Topology 1992
  (Taejon), §2.
-/

public section

open CategoryTheory AlgebraicGeometry TensorProduct

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u v w

variable {K : Type u} [Field K] {A B : AbelianVariety K}

open CoefficientHom

section Defs

variable {R : Type v} [CommRing R] {E : Type w} [Semiring E] [Algebra R E]

/-- A homomorphism $`f : B \longrightarrow A` of abelian varieties, typically the inclusion of an
abelian subvariety, is stable under an action {lean}`ι` of an {lean}`R`-algebra {lean}`E` on
{lean}`A` with coefficients in {lean}`R` when every $`\iota x` restricts along {lean}`f`: some
endomorphism $`\beta` of {lean}`B` with coefficients in {lean}`R` satisfies
$`f \circ \beta = \iota x \circ f`, that is, {lean}`f` intertwines $`\beta` and $`\iota x`. -/
def IsStable (f : B ⟶ A) (ι : E →ₐ[R] R ⊗[ℤ] End A) : Prop :=
  ∀ x : E, ∃ β : R ⊗[ℤ] End B, Intertwines (ofHom R f) β (ι x)

/-- Unfold stability to the existence of a restriction of every element of the action. -/
lemma isStable_iff {f : B ⟶ A} {ι : E →ₐ[R] R ⊗[ℤ] End A} :
    IsStable f ι ↔ ∀ x : E, ∃ β : R ⊗[ℤ] End B, Intertwines (ofHom R f) β (ι x) :=
  Iff.rfl

/-- The identity of {lean}`A` is stable under every action on {lean}`A`. -/
@[simp] lemma isStable_id (ι : E →ₐ[R] R ⊗[ℤ] End A) : IsStable (𝟙 A) ι :=
  fun x ↦ ⟨ι x, by rw [ofHom_id]; exact intertwines_id (ι x)⟩

/-- Every homomorphism is stable under the scalar action of the coefficients. -/
@[simp] lemma isStable_ofId (f : B ⟶ A) : IsStable f (Algebra.ofId R (R ⊗[ℤ] End A)) :=
  fun r ↦ ⟨_, isEquivariant_iff.mp (isEquivariant_ofId (ofHom R f)) r⟩

end Defs

/-- With rational coefficients, a homomorphism $`f : B \longrightarrow A` is stable under an action
{lean}`ι` exactly when for every $`x : E` some nonzero integer $`n` makes $`n \cdot \iota x` the
image of an integral endomorphism $`a` of {lean}`A` that restricts along {lean}`f` to an integral
endomorphism $`b` of {lean}`B`: $`b \gg f = f \gg a`. -/
theorem isStable_iff_exists_comp_eq {E : Type w} [Semiring E] [Algebra ℚ E] {f : B ⟶ A}
    {ι : E →ₐ[ℚ] End0 A} :
    IsStable f ι ↔ ∀ x : E, ∃ n : ℤ, n ≠ 0 ∧ ∃ (a : A ⟶ A) (b : B ⟶ B),
      (1 : ℚ) ⊗ₜ[ℤ] End.ofHom a = n • ι x ∧ b ≫ f = f ≫ a := by
  refine forall_congr' fun x ↦ ⟨fun ⟨β, hβ⟩ ↦ ?_, fun ⟨n, hn, a, b, ha, hab⟩ ↦ ?_⟩
  · obtain ⟨n, hn, b, a, -, ha, hab⟩ := intertwines_ofHom_iff.mp hβ
    exact ⟨n, hn, a, b, ha, hab⟩
  · refine ⟨(n : ℚ)⁻¹ • (1 : ℚ) ⊗ₜ[ℤ] End.ofHom b, intertwines_ofHom_iff.mpr
      ⟨n, hn, b, a, ?_, ha, hab⟩⟩
    rw [← Int.cast_smul_eq_zsmul ℚ, smul_smul, mul_inv_cancel₀ (Int.cast_ne_zero.mpr hn),
      one_smul]

variable {D : Type v} [DivisionRing D] [Algebra K D]

/-- *The degree of an acting division algebra divides the dimension of a stable subvariety.* If a
homomorphism $`f : B \longrightarrow A` that is surjective on stalks, such as a closed immersion, is
stable under an action of a division {lean}`K`-algebra {lean}`D` on {lean}`A` with coefficients in
{lean}`K`, then $`\dim_K D` divides $`\dim_K T_0B`, which is {lean}`dim B` by
{name}`finrank_tangentSpace_eq_dim`. -/
theorem IsStable.finrank_dvd_finrank_tangentSpace {f : B ⟶ A}
    [SurjectiveOnStalks (Hom.toSchemeHom f)] {ι : D →ₐ[K] K ⊗[ℤ] End A} (h : IsStable f ι) :
    Module.finrank K D ∣ Module.finrank K B.TangentSpace := by
  rw [← LinearMap.finrank_range_of_inj (tangentSpaceMap_injective f)]
  refine ((End.tangentSpaceAlgHom A).comp ι).finrank_dvd_finrank_of_mem_invtSubmodule
    fun x ↦ ?_
  obtain ⟨β, hβ⟩ := h x
  -- The differential of `f` intertwines the actions of `β` and `ι x`, so its range is invariant.
  have hd := congrArg CoefficientHom.tangentSpaceMap (intertwines_iff.mp hβ)
  simp only [CoefficientHom.tangentSpaceMap_comp, CoefficientHom.tangentSpaceMap_ofHom,
    CoefficientHom.tangentSpaceMap_endEquiv_symm] at hd
  rintro _ ⟨v, rfl⟩
  refine ⟨End.tangentSpaceAlgHom B β v, ?_⟩
  rw [AlgHom.comp_apply, ← LinearMap.comp_apply, hd, LinearMap.comp_apply]

/-- *A stable abelian subvariety of positive dimension is the whole variety.* Let a division
{lean}`K`-algebra {lean}`E` act on {lean}`A` with coefficients in {lean}`K`, with
$`\dim A \le \dim_K E`. A closed immersion $`f : B \longrightarrow A` from an abelian variety of
positive dimension that is stable under the action is an isomorphism. Over $`\mathbb{Q}`, this
applies to an abelian variety of $`\operatorname{GL}_2(E)`-type, where $`[E : \mathbb{Q}] = \dim A`.
-/
theorem IsStable.isIso {E : Type v} [DivisionRing E] [Algebra K E] {f : B ⟶ A}
    [IsClosedImmersion (Hom.toSchemeHom f)] {ι : E →ₐ[K] K ⊗[ℤ] End A} (h : IsStable f ι)
    (hB : B.dim ≠ 0) (hA : A.dim ≤ Module.finrank K E) : IsIso f := by
  by_contra hf
  have hlt := dim_lt_of_isClosedImmersion_of_not_isIso f hf
  rw [← finrank_tangentSpace_eq_dim, ← finrank_tangentSpace_eq_dim, Nat.cast_lt] at hlt
  rw [← finrank_tangentSpace_eq_dim, Nat.cast_le] at hA
  rw [← finrank_tangentSpace_eq_dim, Nat.cast_ne_zero] at hB
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero hB) h.finrank_dvd_finrank_tangentSpace
  omega

/-- A closed immersion from an abelian variety of positive dimension into {lean}`A`, stable under an
action on {lean}`A` of a division {lean}`K`-algebra {lean}`E` with $`\dim A \le \dim_K E`, is
surjective. -/
theorem IsStable.surjective {E : Type v} [DivisionRing E] [Algebra K E] {f : B ⟶ A}
    [IsClosedImmersion (Hom.toSchemeHom f)] {ι : E →ₐ[K] K ⊗[ℤ] End A} (h : IsStable f ι)
    (hB : B.dim ≠ 0) (hA : A.dim ≤ Module.finrank K E) : Surjective (Hom.toSchemeHom f) := by
  have := h.isIso hB hA
  infer_instance

end TauCeti.AlgebraicGeometry.AbelianVariety
