/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.LinearYoneda
import scripts.DocRoles

set_option doc.verso true

/-!
# Morphisms out of a complex of projectives that is exact in low degrees

Let $`K` be a chain complex indexed by $`\mathbb{N}` in a $`k`-linear abelian category, whose terms
$`K_i` with $`i \le n` are projective. If $`K` is exact in every degree $`i \le n`, then the cochain
complex $`\operatorname{Hom}(K, Y)` of morphisms into any object $`Y` is exact in every degree
$`i \le n` ({forward}`ChainComplex.exactAt_linearYonedaObj_of_projective`). Exactness in degree $`n`
of $`\operatorname{Hom}(K, Y)` uses exactness and projectivity of $`K` in degrees $`\le n` only, not
in degree $`n + 1`.

The proof constructs a contracting homotopy in degrees $`\le n` one degree at a time. Exactness in
degree $`0` makes $`K_1 \longrightarrow K_0` an epimorphism, and projectivity of $`K_0` gives
$`s_0 : K_0 \longrightarrow K_1` with $`s_0 \gg d = 𝟙`. Given $`s_i : K_i \longrightarrow K_{i+1}`
with $`d \gg s_i \gg d = d`, the map $`𝟙 - d \gg s_i` of $`K_{i+1}` is a cycle, so by exactness in
degree $`i + 1` and projectivity of $`K_{i+1}` it lifts to
$`s_{i+1} : K_{i+1} \longrightarrow K_{i+2}` with $`s_{i+1} \gg d + d \gg s_i = 𝟙`
({forward}`ChainComplex.exists_comp_d_eq_sub_d_comp_of_projective`), which again satisfies
$`d \gg s_{i+1} \gg d = d` ({forward}`ChainComplex.exists_d_comp_comp_d_eq_d_of_projective`). A
cocycle $`f : K_{i+1} \longrightarrow Y`, one with $`d \gg f = 0`, is then the coboundary
$`f = d \gg s_i \gg f`.

Applied to the relative singular chains of a pair that is homologically $`n`-connected, this makes
its relative singular cohomology vanish up to degree $`n`, with values in any coefficient object.

## Main results

* {forward}`ChainComplex.exactAt_linearYonedaObj_of_projective`: $`\operatorname{Hom}(K, Y)` is
  exact in degrees $`\le n` when $`K` has projective terms and is exact in degrees $`\le n`.
* {forward}`ChainComplex.exists_comp_d_eq_id_of_projective`,
  {forward}`ChainComplex.exists_comp_d_eq_sub_d_comp_of_projective` and
  {forward}`ChainComplex.exists_d_comp_comp_d_eq_d_of_projective`: the partial contracting homotopy.

## References

* C. Weibel, _An Introduction to Homological Algebra_, Section 2.2 (Comparison Theorem 2.2.6, whose
  inductive construction this follows).
-/

public section

open CategoryTheory Limits

namespace ChainComplex

variable {C : Type*} [Category* C] [Abelian C] (k : Type*) [Ring k] [Linear k C]
  (K : ChainComplex C ℕ) (Y : C)

variable {K} in
/-- *The first step of a contraction.* If a chain complex {lean}`K` is exact in degree $`0` and
$`K_0` is projective, then $`K_1 \longrightarrow K_0` has a section
$`s_0 : K_0 \longrightarrow K_1`. -/
theorem exists_comp_d_eq_id_of_projective [Projective (K.X 0)] (hK : K.ExactAt 0) :
    ∃ s : K.X 0 ⟶ K.X 1, s ≫ K.d 1 0 = 𝟙 _ := by
  rw [HomologicalComplex.exactAt_iff' K 1 0 0 (by simp) (by simp)] at hK
  refine ⟨hK.liftFromProjective (𝟙 _) ?_, hK.liftFromProjective_comp _ _⟩
  rw [Category.id_comp]
  exact K.shape 0 0 (by simp)

variable {K} in
/-- *The inductive step of a contraction.* If a chain complex {lean}`K` is exact in degree $`i + 1`,
$`K_{i+1}` is projective and $`s_i : K_i \longrightarrow K_{i+1}` satisfies $`d \gg s_i \gg d = d`,
then there is $`s_{i+1} : K_{i+1} \longrightarrow K_{i+2}` with $`s_{i+1} \gg d = 𝟙 - d \gg s_i`. -/
theorem exists_comp_d_eq_sub_d_comp_of_projective {i : ℕ} [Projective (K.X (i + 1))]
    (hK : K.ExactAt (i + 1))
    (s : K.X i ⟶ K.X (i + 1)) (hs : K.d (i + 1) i ≫ s ≫ K.d (i + 1) i = K.d (i + 1) i) :
    ∃ s' : K.X (i + 1) ⟶ K.X (i + 2), s' ≫ K.d (i + 2) (i + 1) = 𝟙 _ - K.d (i + 1) i ≫ s := by
  rw [HomologicalComplex.exactAt_iff' K (i + 2) (i + 1) i (by simp) (by simp)] at hK
  refine ⟨hK.liftFromProjective (𝟙 _ - K.d (i + 1) i ≫ s) ?_, hK.liftFromProjective_comp _ _⟩
  -- `(𝟙 - d ≫ s) ≫ d = d - d ≫ s ≫ d`, which vanishes by `hs`.
  rw [HomologicalComplex.shortComplexFunctor'_obj_g, Preadditive.sub_comp, Category.id_comp,
    Category.assoc, hs, sub_self]

variable {K} in
/-- In a chain complex whose terms in degrees $`\le n` are projective and which is exact in degrees
$`\le n`, every term $`K_i` with $`i \le n` has a map $`s_i : K_i \longrightarrow K_{i+1}` with
$`d \gg s_i \gg d = d`, where $`d : K_{i+1} \longrightarrow K_i`. -/
theorem exists_d_comp_comp_d_eq_d_of_projective {n : ℕ} (hP : ∀ i ≤ n, Projective (K.X i))
    (hK : ∀ i ≤ n, K.ExactAt i) :
    ∀ i ≤ n, ∃ s : K.X i ⟶ K.X (i + 1), K.d (i + 1) i ≫ s ≫ K.d (i + 1) i = K.d (i + 1) i
  | 0, _ => by
    have := hP 0 (Nat.zero_le n)
    obtain ⟨s, hs⟩ := exists_comp_d_eq_id_of_projective (hK 0 (Nat.zero_le n))
    exact ⟨s, by rw [hs, Category.comp_id]⟩
  | i + 1, hi => by
    have := hP (i + 1) hi
    obtain ⟨s, hs⟩ := exists_d_comp_comp_d_eq_d_of_projective hP hK i (by lia)
    obtain ⟨s', hs'⟩ := exists_comp_d_eq_sub_d_comp_of_projective (hK (i + 1) hi) s hs
    refine ⟨s', ?_⟩
    rw [hs', Preadditive.comp_sub, Category.comp_id, K.d_comp_d_assoc, zero_comp, sub_zero]

/-- *Morphisms out of a complex of projectives exact in low degrees.* If a chain complex {lean}`K`
indexed by $`\mathbb{N}` has projective terms and is exact in every degree $`\le n`, then the
cochain complex $`\operatorname{Hom}(K, Y)` is exact in every degree $`\le n`, for every object
{lean}`Y`. Only the terms of {lean}`K` in degrees $`\le n` need to be projective. -/
theorem exactAt_linearYonedaObj_of_projective {n : ℕ} (hP : ∀ i ≤ n, Projective (K.X i))
    (hK : ∀ i ≤ n, K.ExactAt i) {i : ℕ} (hi : i ≤ n) : (K.linearYonedaObj k Y).ExactAt i := by
  have := hP 0 (Nat.zero_le n)
  cases i with
  | zero =>
    rw [exactAt_linearYonedaObj_zero_iff]
    intro f hf
    obtain ⟨s, hs⟩ := exists_comp_d_eq_id_of_projective (hK 0 (Nat.zero_le n))
    rw [← Category.id_comp f, ← hs, Category.assoc, hf, comp_zero]
  | succ i =>
    rw [exactAt_linearYonedaObj_succ_iff]
    intro f hf
    have := hP (i + 1) hi
    obtain ⟨s, hs⟩ := exists_d_comp_comp_d_eq_d_of_projective hP hK i (by lia)
    obtain ⟨s', hs'⟩ := exists_comp_d_eq_sub_d_comp_of_projective (hK (i + 1) hi) s hs
    -- `f = (s' ≫ d + d ≫ s) ≫ f = s' ≫ d ≫ f + d ≫ s ≫ f`, and `d ≫ f = 0`.
    refine ⟨s ≫ f, ?_⟩
    calc K.d (i + 1) i ≫ s ≫ f = (s' ≫ K.d (i + 2) (i + 1) + K.d (i + 1) i ≫ s) ≫ f := by
          rw [Preadditive.add_comp, Category.assoc, hf, comp_zero, zero_add, Category.assoc]
      _ = f := by rw [hs', sub_add_cancel, Category.id_comp]

end ChainComplex
