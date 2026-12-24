/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Exact.Abelian
public import TauCeti.CategoryTheory.Exact.Resolution.OfConflations
import scripts.DocRoles

set_option doc.verso true

/-!
# Finite resolutions from bounded exact complexes

A finite $`P`-resolution of $`X` in an exact category is recorded recursively, as a chain of
conflations

```
K₁ ↪ Q₀ ↠ X,   K₂ ↪ Q₁ ↠ K₁,   …,   Kₙ ↪ Qₙ₋₁ ↠ Kₙ₋₁,
```

and {name}`TauCeti.ExactStructure.FiniteResolution.toChainComplex` splices such a chain into a
bounded augmented chain complex. This file goes the other way for the canonical exact structure of
an abelian category. Let $`K` be a chain complex with an augmentation
$`\varepsilon : K_0 \longrightarrow X` such that

```
0 = Kₙ₊₁ ⟶ Kₙ ⟶ ⋯ ⟶ K₁ ⟶ K₀ ⟶ X ⟶ 0
```

is exact and every $`K_i` with $`i \le n` satisfies $`P`. Cutting it at the kernels
$`Z_{i+1} = \ker (K_i \longrightarrow Z_i)`, starting from $`Z_0 = X`, gives short exact sequences
$`Z_{i+1} \hookrightarrow K_i \twoheadrightarrow Z_i`, and $`K_n \longrightarrow Z_n` is an
isomorphism, so $`Z_n` satisfies $`P` once $`P` is closed under isomorphisms. The result is a finite
$`P`-resolution of $`X` of length $`n`.

When $`K` vanishes in all degrees above $`n`, the complex of this resolution is isomorphic to $`K`,
compatibly with the augmentations, so passing from the complex to the recursive presentation loses
nothing. Alternating sums along the resolution are alternating sums of the terms
$`K_0, \ldots, K_n`.

## Main definitions

* {forward}`TauCeti.ExactStructure.FiniteResolution.ofChainComplex`: the finite resolution obtained
  from an augmented complex exact in degrees $`0, \ldots, n` with $`K_{n+1} = 0`.
* {forward}`TauCeti.ExactStructure.FiniteResolution.toChainComplexOfChainComplexIso`: the complex of
  that resolution is the original complex, when the latter vanishes above the length.

## Main results

* {forward}`TauCeti.ExactStructure.FiniteResolution.length_ofChainComplex`: the resolution has
  length $`n`.
* {forward}`TauCeti.ExactStructure.FiniteResolution.toChainComplexOfChainComplexIso_hom_f_zero_comp`:
  the identification of complexes carries the augmentation of the resolution to $`\varepsilon`.
* {forward}`TauCeti.ExactStructure.FiniteResolution.foldAlternating_ofChainComplex`: an alternating
  fold along the resolution is the alternating sum over the terms $`K_0, \ldots, K_n`.

## Implementation notes

The kernels $`Z_i` are built by recursion from $`Z_0 = X`, each together with the map
$`K_i \longrightarrow Z_i` induced by the differential, so that no exactness is needed to define
them. This recursion is reducible, so that $`Z_0` is $`X` up to reducible unfolding and the
resolution of $`Z_0` built below is literally a resolution of $`X` for {tactic}`rw` and
{tactic}`simp`. The resolution itself is assembled by
{name}`TauCeti.ExactStructure.FiniteResolution.ofConflations`, starting from the deep end $`Z_n`.
Only the exactness of the complex in degrees $`0, \ldots, n` and the vanishing of $`K_{n+1}` are
used; the terms above $`n + 1` are irrelevant to the construction.

## References

* Theo Bühler, _Exact categories_, Expositiones Mathematicae *28* (2010), 1--69, Section 10,
  for acyclic complexes as complexes spliced from conflations, and Section 12 for resolutions.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace TauCeti.ExactStructure.FiniteResolution

variable {C : Type u} [Category.{v} C] [Abelian C] {P : ObjectProperty C}
  {X : C} {K : ChainComplex C ℕ} {ε : K.X 0 ⟶ X} {hε : K.d 1 0 ≫ ε = 0}

section Syzygy

variable (K ε hε)

/-- The kernels $`Z_i` cutting an augmented complex into short complexes, each together with the map
$`K_i \longrightarrow Z_i` induced by the differential and the fact that it kills the incoming
differential: $`Z_0 = X` with the augmentation, and $`Z_{i+1}` is the kernel of
$`K_i \longrightarrow Z_i`. -/
@[reducible] private noncomputable def stage :
    (i : ℕ) → (Z : C) × {g : K.X i ⟶ Z // K.d (i + 1) i ≫ g = 0}
  | 0 => ⟨X, ε, hε⟩
  | i + 1 => ⟨kernel (stage i).2.val, kernel.lift _ (K.d (i + 1) i) (stage i).2.property, by
      ext
      simp⟩

/-- The {lean}`i`-th kernel $`Z_i` of the augmented complex. -/
@[reducible] private noncomputable def syz (i : ℕ) : C := (stage K ε hε i).1

/-- The map $`K_i \longrightarrow Z_i` induced by the differential, or by the augmentation for
$`i = 0`. -/
private noncomputable def syzπ (i : ℕ) : K.X i ⟶ syz K ε hε i := (stage K ε hε i).2.val

private theorem syzπ_zero : syzπ K ε hε 0 = ε := rfl

private theorem d_comp_syzπ (i : ℕ) : K.d (i + 1) i ≫ syzπ K ε hε i = 0 :=
  (stage K ε hε i).2.property

/-- The inclusion $`Z_{i+1} \hookrightarrow K_i` of the kernel of $`K_i \longrightarrow Z_i`. -/
private noncomputable def syzι (i : ℕ) : syz K ε hε (i + 1) ⟶ K.X i :=
  kernel.ι (syzπ K ε hε i)

private instance mono_syzι (i : ℕ) : Mono (syzι K ε hε i) :=
  inferInstanceAs (Mono (kernel.ι (syzπ K ε hε i)))

private theorem syzι_comp_syzπ (i : ℕ) : syzι K ε hε i ≫ syzπ K ε hε i = 0 :=
  kernel.condition _

private theorem syzπ_succ_comp_syzι (i : ℕ) :
    syzπ K ε hε (i + 1) ≫ syzι K ε hε i = K.d (i + 1) i :=
  kernel.lift_ι _ _ _

end Syzygy

section Exactness

variable {n : ℕ}
  (h₀ : (ShortComplex.mk (K.d 1 0) ε hε).Exact)
  (hK : ∀ i < n, (ShortComplex.mk (K.d (i + 2) (i + 1)) (K.d (i + 1) i)
    (K.d_comp_d _ _ _)).Exact)
  (hn : IsZero (K.X (n + 1)))

include h₀ hK in
/-- The differential into $`K_i` and the map $`K_i \longrightarrow Z_i` form an exact sequence, in
the degrees where the complex is exact. -/
private theorem exact_syzπ {i : ℕ} (hi : i ≤ n) :
    (ShortComplex.mk (K.d (i + 1) i) (syzπ K ε hε i) (d_comp_syzπ K ε hε i)).Exact := by
  cases i with
  | zero => exact h₀
  | succ i =>
    -- Postcomposing `Kᵢ₊₁ ⟶ Zᵢ₊₁` with the monomorphism `Zᵢ₊₁ ↪ Kᵢ` gives the differential.
    refine (ShortComplex.exact_iff_of_epi_of_isIso_of_mono
      (S₁ := ShortComplex.mk _ (syzπ K ε hε (i + 1)) (d_comp_syzπ K ε hε (i + 1)))
      (S₂ := ShortComplex.mk _ _ (K.d_comp_d (i + 2) (i + 1) i))
      { τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := syzι K ε hε i
        comm₂₃ := by rw [Category.id_comp, syzπ_succ_comp_syzι] }).2 (hK i (by omega))

include h₀ hK in
/-- The map $`K_i \longrightarrow Z_i` is an epimorphism in the degrees where the complex is exact.
-/
private theorem epi_syzπ [Epi ε] {i : ℕ} (hi : i ≤ n) : Epi (syzπ K ε hε i) := by
  cases i with
  | zero => exact (inferInstance : Epi ε)
  | succ i => exact (exact_syzπ h₀ hK (i := i) (by omega)).epi_kernelLift

include h₀ hK hn in
/-- The last map $`K_n \longrightarrow Z_n` is an isomorphism, because $`K_{n+1}` vanishes. -/
private theorem isIso_syzπ [Epi ε] : IsIso (syzπ K ε hε n) := by
  have := epi_syzπ h₀ hK (le_refl n)
  have := (exact_syzπ h₀ hK (le_refl n)).mono_g (hn.eq_of_src _ _)
  exact isIso_of_mono_of_epi _

include h₀ hK in
/-- Below the length, $`Z_{i+1} \hookrightarrow K_i \twoheadrightarrow Z_i` is a short exact
sequence. -/
private theorem conflation_syz [Epi ε] {i : ℕ} (hi : i < n) :
    (ExactStructure.abelian C).Conflation
      (ShortComplex.mk (syzι K ε hε i) (syzπ K ε hε i) (syzι_comp_syzπ K ε hε i)) := by
  have := epi_syzπ h₀ hK hi.le
  exact abelian_conflation_of_epi (syzπ K ε hε i)

variable [Epi ε] [P.IsClosedUnderIsomorphisms] (hP : ∀ i ≤ n, P (K.X i))

/-- *The finite resolution of a bounded exact augmented complex.* If
$`0 \longrightarrow K_n \longrightarrow \cdots \longrightarrow K_0 \longrightarrow X \longrightarrow 0`
is exact, with $`K_{n+1} = 0` and every $`K_i` for $`i \le n` satisfying {lean}`P`, then cutting it
at the kernels of its maps gives a finite {lean}`P`-resolution of {lean}`X` for the canonical exact
structure, of length {lean}`n`. -/
noncomputable def ofChainComplex : (ExactStructure.abelian C).FiniteResolution P X :=
  haveI := isIso_syzπ h₀ hK hn
  ofConflations (syzι K ε hε) (syzπ K ε hε) (fun i _ ↦ syzι_comp_syzπ K ε hε i)
    (fun _ hi ↦ conflation_syz h₀ hK hi) hP

/-- The resolution of an exact augmented complex with $`K_{n+1} = 0` has length {lean}`n`, the
truncation degree; the terms of the complex above $`n + 1` play no role. -/
@[simp]
theorem length_ofChainComplex : (ofChainComplex h₀ hK hn hP).length = n := by
  have := isIso_syzπ h₀ hK hn
  exact length_ofConflations ..

/-- *Alternating sums along the resolution of a bounded exact complex* are the alternating sums
$`f K_0 - f K_1 + \cdots + (-1)^n f K_n` over the terms of the complex, for any {lean}`f` invariant
under isomorphism. -/
theorem foldAlternating_ofChainComplex {A : Type*} [AddCommGroup A] (f : ∀ Z : C, P Z → A)
    (hf : ∀ {Y Z : C} (_ : Y ≅ Z) (hY : P Y) (hZ : P Z), f Y hY = f Z hZ) :
    (ofChainComplex h₀ hK hn hP).foldAlternating f =
      ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • f (K.X i) (hP i (Nat.le_of_lt_succ i.isLt)) := by
  have := isIso_syzπ h₀ hK hn
  exact foldAlternating_ofConflations _ _ _ _ hP f hf

section Complex

variable (hzero : ∀ i, n < i → IsZero (K.X i))

/-- The complex of the resolution of a bounded exact complex is isomorphic to that complex,
when it vanishes in all degrees above the length. -/
noncomputable def toChainComplexOfChainComplexIso :
    (ofChainComplex h₀ hK (hzero _ n.lt_succ_self) hP).toChainComplex ≅ K :=
  haveI := isIso_syzπ h₀ hK (hzero _ n.lt_succ_self)
  toChainComplexOfConflationsIso (syzι K ε hε) (syzπ K ε hε)
    (fun i _ ↦ syzι_comp_syzπ K ε hε i) (fun _ hi ↦ conflation_syz h₀ hK hi) hP hzero
    (fun i _ ↦ syzπ_succ_comp_syzι K ε hε i)

/-- The identification of complexes carries the augmentation of the resolution to the
augmentation {lean}`ε` of the complex. -/
@[reassoc (attr := simp)]
theorem toChainComplexOfChainComplexIso_hom_f_zero_comp :
    (toChainComplexOfChainComplexIso h₀ hK hP hzero).hom.f 0 ≫ ε =
      (ofChainComplex h₀ hK (hzero _ n.lt_succ_self) hP).aug := by
  have := isIso_syzπ h₀ hK (hzero _ n.lt_succ_self)
  simpa only [toChainComplexOfChainComplexIso, ofChainComplex, syzπ_zero] using
    toChainComplexOfConflationsIso_hom_f_zero_comp
    (syzι K ε hε) (syzπ K ε hε) (fun i _ ↦ syzι_comp_syzπ K ε hε i)
    (fun _ hi ↦ conflation_syz h₀ hK hi) hP hzero (fun i _ ↦ syzπ_succ_comp_syzι K ε hε i)

end Complex

end Exactness

end TauCeti.ExactStructure.FiniteResolution
