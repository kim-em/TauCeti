/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Ordered
public import TauCeti.Data.List.MonomialWord
import scripts.DocRoles

set_option doc.verso true

/-!
# Ordered PBW monomials indexed by exponent vectors

Let $`X_1, \ldots, X_m` be a family in a Lie algebra $`L`. The ordered PBW monomials of degree at
most $`k` in this family are exactly the monomials
$`X^{\alpha} = X_1^{\alpha_1} \cdots X_m^{\alpha_m}` of the exponent vectors $`\alpha` with
$`|\alpha| \le k`, that is, of the indices in {forward_lean}`TauCeti.SobolevIndex m k`. When the
family spans $`L`, the spanning half of the Poincaré–Birkhoff–Witt theorem then shows that under any
algebra map $`\varphi` out of $`U(L)`, the image $`\varphi(X_{i_1}) \cdots \varphi(X_{i_n})` of a
word of length at most $`k` is a linear combination of the images $`\varphi(X^{\alpha})` of these
ordered monomials.

## Main results

* {forward}`TauCeti.UniversalEnvelopingAlgebra.range_pbwMonomial_monomialWord_eq_orderedPBWMonomials`:
  the ordered PBW monomials of degree at most $`k` are the monomials $`X^{\alpha}` with
  $`|\alpha| \le k`.
* {forward}`TauCeti.UniversalEnvelopingAlgebra.prod_map_mem_span_monomialWord`: under an algebra map
  out of $`U(L)`, words of length at most $`k` are combinations of ordered monomials of degree at
  most $`k`.

## References

* J. E. Humphreys, _Introduction to Lie Algebras and Representation Theory_, Chapter V, §17.
-/

public section

namespace TauCeti.UniversalEnvelopingAlgebra

/-- The ordered PBW monomials of degree at most {lean}`k` in a family $`X_1, \ldots, X_m` are
exactly the monomials $`X^{\alpha} = X_1^{\alpha_1} \cdots X_m^{\alpha_m}` of the exponent vectors
$`\alpha` in {lean}`SobolevIndex m k`. -/
theorem range_pbwMonomial_monomialWord_eq_orderedPBWMonomials (R : Type*) (L : Type*)
    [CommRing R] [LieRing L] [LieAlgebra R L] {m : ℕ} (X : Fin m → L) (k : ℕ) :
    Set.range (fun α : SobolevIndex m k ↦ pbwMonomial R L X (monomialWord α.exponent)) =
      orderedPBWMonomials R L X k := by
  ext a
  refine ⟨?_, ?_⟩
  · rintro ⟨α, rfl⟩
    refine pbwMonomial_mem_orderedPBWMonomials R L X (pairwise_monomialWord _) ?_
    rw [length_monomialWord]
    simpa only [SobolevIndex.exponent_apply] using α.property
  · intro ha
    obtain ⟨word, hsorted, hlength, rfl⟩ := (mem_orderedPBWMonomials_iff R L X).1 ha
    obtain ⟨α, hα⟩ := exists_sobolevIndex_monomialWord_eq hsorted hlength
    exact ⟨α, congrArg (pbwMonomial R L X) hα⟩

/-- *Words are combinations of ordered monomials in any representation of $`U(L)`.* For an algebra
map {lean}`φ` out of $`U(L)` and a spanning family $`X_1, \ldots, X_m` of {lean}`L`, write
$`D i = \varphi(X_i)`. The product $`D_w = D_{i_1} \cdots D_{i_n}` along a word {lean}`w` of length
at most {lean}`k` is an {lean}`R`-combination of the ordered monomials
$`D^{\alpha} = D_1^{\alpha_1} \cdots D_m^{\alpha_m}` with $`|\alpha| \le k`. -/
theorem prod_map_mem_span_monomialWord (R : Type*) {L A : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] [Ring A] [Algebra R A] (φ : _root_.UniversalEnvelopingAlgebra R L →ₐ[R] A)
    {m : ℕ} (X : Fin m → L) (hX : Submodule.span R (Set.range X) = ⊤) {k : ℕ}
    {w : List (Fin m)} (hw : w.length ≤ k) :
    (w.map fun i ↦ φ (_root_.UniversalEnvelopingAlgebra.ι R (X i))).prod ∈ Submodule.span R
      (Set.range fun α : SobolevIndex m k ↦
        ((monomialWord α.exponent).map fun i ↦
          φ (_root_.UniversalEnvelopingAlgebra.ι R (X i))).prod) := by
  have hφ : ∀ w : List (Fin m), φ (pbwMonomial R L X w) =
      (w.map fun i ↦ φ (_root_.UniversalEnvelopingAlgebra.ι R (X i))).prod := fun w ↦ by
    simp [pbwMonomial_def, map_list_prod, List.map_map, Function.comp_def]
  have hmem : pbwMonomial R L X w ∈ Submodule.span R
      (Set.range fun α : SobolevIndex m k ↦ pbwMonomial R L X (monomialWord α.exponent)) := by
    rw [range_pbwMonomial_monomialWord_eq_orderedPBWMonomials,
      span_orderedPBWMonomials_eq_pbwFiltration R L X hX]
    exact pbwFiltration_mono R L hw (pbwMonomial_mem_pbwFiltration R L X w)
  have h := Submodule.apply_mem_span_image_of_mem_span φ.toLinearMap hmem
  rw [← Set.range_comp] at h
  simpa only [AlgHom.toLinearMap_apply, Function.comp_def, hφ] using h

end TauCeti.UniversalEnvelopingAlgebra
