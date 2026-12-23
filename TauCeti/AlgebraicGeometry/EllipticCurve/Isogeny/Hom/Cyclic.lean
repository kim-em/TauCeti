/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Ring
-- Proof-only: the dual of a nonzero morphism is nonzero.
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Basic
-- Proof-only: the group of morphisms is torsion-free.
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Hom
import scripts.DocRoles

set_option doc.verso true

/-!
# Morphisms into a curve without complex multiplication form a cyclic group

Let $`W_1` and $`W_2` be elliptic curves over a field $`F` such that every endomorphism of $`W_2`
defined over $`F` is multiplication by an integer. Then the group $`\operatorname{Hom} W_1 W_2` of
morphisms $`W_1 \to W_2` over $`F` is cyclic. If it is nonzero it is infinite cyclic: it has a
nonzero generator $`f_0`, and every morphism is $`n \cdot f_0` for a unique integer $`n`. The degree
of $`n \cdot f_0` is then $`n^2 \cdot \deg f_0` ({name}`TauCeti.Isogeny.Hom.degree_zsmul`), so the
nonzero morphisms $`W_1 \to W_2` are the multiples of one isogeny of minimal degree.

Indeed, if $`f : W_1 \to W_2` is nonzero then so is its dual $`\hat{f} : W_2 \to W_1`, and
precomposition with $`\hat{f}` is an injective additive map from $`\operatorname{Hom} W_1 W_2` into
the endomorphisms of $`W_2`, which are the cyclic group $`\mathbb{Z}`. A subgroup of a cyclic group
is cyclic, and the group of morphisms is torsion-free, so a nonzero cyclic group of morphisms is
infinite cyclic. No hypothesis on $`F` is needed: the dual isogeny exists over every field.

The hypothesis on the endomorphisms of $`W_2` cannot be dropped. When $`F` contains a square root
$`i` of $`-1`, the curve $`y^2 = x^3 + a_4x` has the automorphism $`(x, y) \mapsto (-x, iy)`,
through which the Gaussian integers $`\mathbb{Z}[i]` act faithfully on it
({name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.ComplexMultiplication")}`WeierstrassCurve.gaussianIntCMAction`).
Its endomorphism group then contains a copy of $`\mathbb{Z}[i] \cong \mathbb{Z}^2` and is not cyclic
({name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.ComplexMultiplication")}`WeierstrassCurve.not_isAddCyclic_hom_of_a₆_eq_zero`,
in {module -checked}`TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.ComplexMultiplication`).

## Main results

* {forward}`TauCeti.Isogeny.Hom.isAddCyclic_of_surjective_intCast`: if every endomorphism of $`W_2`
  is an integer, $`\operatorname{Hom} W_1 W_2` is cyclic.
* {forward}`TauCeti.Isogeny.Hom.exists_generator_of_surjective_intCast`: if moreover some morphism
  $`W_1 \to W_2` is nonzero, there is a nonzero $`f_0` with every morphism $`n \cdot f_0` for a
  unique $`n : \mathbb{Z}`.

## References

* {cite "silverman2009"}[J. Silverman, _The Arithmetic of Elliptic Curves_], III.6.1 for the dual
  isogeny and III.4.2(b) for the torsion-freeness of the group of morphisms.
* J. S. Milne, _Abelian varieties_, I Theorem 10.15, for the finite generation of the group of
  homomorphisms between abelian varieties, of which this is the rank one case for elliptic curves.
-/

public section

namespace TauCeti.Isogeny.Hom

variable {F : Type*} [Field F] {W₁ W₂ : WeierstrassCurve.Affine F} [W₁.IsElliptic]
  [W₂.IsElliptic]

/-- *Morphisms into a curve with only integer endomorphisms form a cyclic group.* If every
endomorphism of {lean}`W₂` is multiplication by an integer, the group {lean}`Hom W₁ W₂` is cyclic: a
nonzero $`f : W_1 \to W_2` has a nonzero dual $`\hat{f}`, and $`g \mapsto g \circ \hat{f}` embeds
{lean}`Hom W₁ W₂` into the endomorphisms of {lean}`W₂`. -/
theorem isAddCyclic_of_surjective_intCast (h : Function.Surjective (Int.cast : ℤ → Hom W₂ W₂)) :
    IsAddCyclic (Hom W₁ W₂) := by
  by_cases hHom : ∃ f : Hom W₁ W₂, f ≠ 0
  · obtain ⟨f, hf⟩ := hHom
    have : IsAddCyclic (Hom W₂ W₂) := isAddCyclic_of_surjective (Int.castAddHom _) h
    exact isAddCyclic_of_injective (compRightHom f.dual)
      (compRightHom_injective (dual_eq_zero_iff.not.mpr hf))
  · push Not at hHom
    have : Subsingleton (Hom W₁ W₂) := ⟨fun f g ↦ (hHom f).trans (hHom g).symm⟩
    infer_instance

/-- *The morphisms into a curve with only integer endomorphisms are the multiples of one isogeny.*
If every endomorphism of {lean}`W₂` is multiplication by an integer and some morphism $`W_1 \to W_2`
is nonzero, then there is a nonzero $`f_0 : W_1 \to W_2` such that every morphism is $`n \cdot f_0`
for a unique integer $`n`. A nonzero morphism then has $`n \ne 0`, and the degree of $`n \cdot f_0`
is $`n^2 \cdot \deg f_0` ({name}`TauCeti.Isogeny.Hom.degree_zsmul`). -/
theorem exists_generator_of_surjective_intCast
    (h : Function.Surjective (Int.cast : ℤ → Hom W₂ W₂)) {f : Hom W₁ W₂} (hf : f ≠ 0) :
    ∃ f₀ : Hom W₁ W₂, f₀ ≠ 0 ∧ ∀ g : Hom W₁ W₂, ∃! n : ℤ, n • f₀ = g := by
  have := isAddCyclic_of_surjective_intCast (W₁ := W₁) h
  obtain ⟨f₀, hf₀⟩ := IsAddCyclic.exists_generator (α := Hom W₁ W₂)
  have h0 : f₀ ≠ 0 := by
    rintro rfl
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp (hf₀ f)
    exact hf (by rw [← hn, smul_zero])
  refine ⟨f₀, h0, fun g ↦ ?_⟩
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp (hf₀ g)
  exact ⟨n, hn, fun m hm ↦ IsAddTorsionFree.zsmul_left_injective h0 (hm.trans hn.symm)⟩

end TauCeti.Isogeny.Hom
