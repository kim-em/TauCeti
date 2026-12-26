/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.HomologySequenceLemmas
public import TauCeti.RepresentationTheory.Homological.TateCohomology.Linear
import TauCeti.GroupTheory.Index.Exact
import scripts.DocRoles

set_option doc.verso true

/-!
# Consequences of the long exact sequence in Tate cohomology

For a short exact sequence of representations
$`0 \longrightarrow X_1 \longrightarrow X_2 \longrightarrow X_3 \longrightarrow 0` of a finite group
$`G`, the Tate cohomology groups form a long exact sequence

```
⋯ ⟶ Ĥⁿ(G, X₁) ⟶ Ĥⁿ(G, X₂) ⟶ Ĥⁿ(G, X₃) ⟶ Ĥⁿ⁺¹(G, X₁) ⟶ Ĥⁿ⁺¹(G, X₂) ⟶ ⋯
```

{forward}`TateCohomology.exact₂` gives exactness at the middle term alongside Mathlib's
{name}`TateCohomology.exact₁` and {name}`TateCohomology.exact₃` at the outer terms.

## Vanishing and orders

* {forward}`TauCeti.TateCohomology.map_f_surjective_of_isZero_X₃`,
  {forward}`TauCeti.TateCohomology.map_f_injective_of_isZero_X₃` and
  {forward}`TauCeti.TateCohomology.isZero_X₃_of_surjective_of_injective` characterize the vanishing
  of $`\hat{H}^n(G, X_3)` by surjectivity in degree $`n` and injectivity in degree $`n + 1` of the
  map induced by $`X_1 \longrightarrow X_2`. This is used in the three-degree isomorphism criterion.
* {forward}`TauCeti.TateCohomology.isZero_X₁_of_surjective_of_injective` gives the analogous
  vanishing result for $`\hat{H}^{n+1}(G, X_1)` from the map induced by $`X_2 \longrightarrow X_3`.
* If two terms surrounding a third in the long exact sequence vanish, so does the third.
* {forward}`TauCeti.TateCohomology.natCard_tateCohomology_dvd_of_shortExact` bounds the order of the
  middle group by divisibility.

## Connecting maps

* {forward}`TauCeti.TateCohomology.δ_bijective_of_isZero_X₂` gives bijectivity when the middle term
  vanishes in consecutive degrees.
* {forward}`TauCeti.TateCohomology.isIso_map_τ₁_of_isIso_δ` transports isomorphisms along connecting
  maps.
* {forward}`TauCeti.TateCohomology.δ_comp_δ_eq_neg` gives the sign rule for a $`3 \times 3` diagram
  with short exact rows and short exact outer columns. This sign appears in the cup product rule.
-/

public section

universe u

open CategoryTheory Limits TateCohomology

variable {k G : Type u} [CommRing k] [Group G] [Fintype G]

/-- Exactness at the middle term $`\hat{H}^n(G, X_2)` in the long exact sequence of Tate cohomology.
-/
theorem TateCohomology.exact₂ {S : ShortComplex (Rep k G)} (hS : S.ShortExact) (n : ℤ) :
    (S.map (tateCohomologyFunctor n)).Exact :=
  (map_tateComplexFunctor_shortExact hS).homology_exact₂ n

namespace TauCeti.TateCohomology

section ShortExact

variable {S : ShortComplex (Rep k G)} (hS : S.ShortExact)
include hS

/-! ### Vanishing criteria for the outer terms -/

/-- If $`\hat{H}^n(G, X_3) = 0`, the map $`\hat{H}^n(G, X_1) \longrightarrow \hat{H}^n(G, X_2)`
induced by $`X_1 \longrightarrow X_2` is surjective. -/
theorem map_f_surjective_of_isZero_X₃ (n : ℤ) (h : IsZero (tateCohomology S.X₃ n)) :
    Function.Surjective ((tateCohomologyFunctor n).map S.f) := by
  rw [← ModuleCat.epi_iff_surjective]
  exact (exact₂ hS n).epi_f (h.eq_zero_of_tgt _)

/-- If $`\hat{H}^m(G, X_3) = 0`, the map $`\hat{H}^n(G, X_1) \longrightarrow \hat{H}^n(G, X_2)`
induced by $`X_1 \longrightarrow X_2` is injective in the next degree $`n = m + 1`. -/
theorem map_f_injective_of_isZero_X₃ (m n : ℤ) (hmn : m + 1 = n)
    (h : IsZero (tateCohomology S.X₃ m)) :
    Function.Injective ((tateCohomologyFunctor n).map S.f) := by
  subst hmn
  rw [← ModuleCat.mono_iff_injective]
  exact (exact₁ hS m).mono_g (h.eq_zero_of_src _)

/-- If the map induced by $`X_1 \longrightarrow X_2` on Tate cohomology is surjective in degree
{lean}`m` and injective in degree $`n = m + 1`, then $`\hat{H}^m(G, X_3) = 0`. -/
theorem isZero_X₃_of_surjective_of_injective (m n : ℤ) (hmn : m + 1 = n)
    (hsurj : Function.Surjective ((tateCohomologyFunctor m).map S.f))
    (hinj : Function.Injective ((tateCohomologyFunctor n).map S.f)) :
    IsZero (tateCohomology S.X₃ m) := by
  subst hmn
  exact (exact₃ hS m).isZero_X₂
    ((exact₂ hS m).epi_f_iff.mp ((ModuleCat.epi_iff_surjective _).mpr hsurj))
    ((exact₁ hS m).mono_g_iff.mp ((ModuleCat.mono_iff_injective _).mpr hinj))

/-- If the map induced by $`X_2 \longrightarrow X_3` on Tate cohomology is surjective in degree
{lean}`m` and injective in degree $`n = m + 1`, then $`\hat{H}^n(G, X_1) = 0`. -/
theorem isZero_X₁_of_surjective_of_injective (m n : ℤ) (hmn : m + 1 = n)
    (hsurj : Function.Surjective ((tateCohomologyFunctor m).map S.g))
    (hinj : Function.Injective ((tateCohomologyFunctor n).map S.g)) :
    IsZero (tateCohomology S.X₁ n) := by
  subst hmn
  exact (exact₁ hS m).isZero_X₂
    ((exact₃ hS m).epi_f_iff.mp ((ModuleCat.epi_iff_surjective _).mpr hsurj))
    ((exact₂ hS (m + 1)).mono_g_iff.mp ((ModuleCat.mono_iff_injective _).mpr hinj))

/-! ### Two-out-of-three vanishing and divisibility -/

/-- If $`\hat{H}^n(G, X_1) = 0` and $`\hat{H}^n(G, X_3) = 0`, then $`\hat{H}^n(G, X_2) = 0`. -/
theorem isZero_X₂_of_isZero_X₁_of_isZero_X₃ (n : ℤ) (h₁ : IsZero (tateCohomology S.X₁ n))
    (h₃ : IsZero (tateCohomology S.X₃ n)) : IsZero (tateCohomology S.X₂ n) :=
  (exact₂ hS n).isZero_of_both_isZero h₁ h₃

/-- If $`\hat{H}^m(G, X_2) = 0` and $`\hat{H}^n(G, X_1) = 0` in the next degree $`n = m + 1`, then
$`\hat{H}^m(G, X_3) = 0`. -/
theorem isZero_X₃_of_isZero_X₂_of_isZero_X₁ (m n : ℤ) (hmn : m + 1 = n)
    (h₂ : IsZero (tateCohomology S.X₂ m)) (h₁ : IsZero (tateCohomology S.X₁ n)) :
    IsZero (tateCohomology S.X₃ m) := by
  subst hmn
  exact (exact₃ hS m).isZero_of_both_isZero h₂ h₁

/-- If $`\hat{H}^m(G, X_3) = 0` and $`\hat{H}^n(G, X_2) = 0` in the next degree $`n = m + 1`, then
$`\hat{H}^n(G, X_1) = 0`. -/
theorem isZero_X₁_of_isZero_X₃_of_isZero_X₂ (m n : ℤ) (hmn : m + 1 = n)
    (h₃ : IsZero (tateCohomology S.X₃ m)) (h₂ : IsZero (tateCohomology S.X₂ n)) :
    IsZero (tateCohomology S.X₁ n) := by
  subst hmn
  exact (exact₁ hS m).isZero_of_both_isZero h₃ h₂

/-- The order of $`\hat{H}^n(G, X_2)` divides the product of the orders of $`\hat{H}^n(G, X_1)` and
$`\hat{H}^n(G, X_3)`. In particular it is finite whenever both outer groups are finite. -/
theorem natCard_tateCohomology_dvd_of_shortExact (n : ℤ) :
    Nat.card (tateCohomology S.X₂ n) ∣
      Nat.card (tateCohomology S.X₁ n) * Nat.card (tateCohomology S.X₃ n) :=
  AddMonoidHom.card_dvd_card_mul_card_of_ker_le_range
    ((tateCohomologyFunctor n).map S.f).hom.toAddMonoidHom
    ((tateCohomologyFunctor n).map S.g).hom.toAddMonoidHom
    ((ShortComplex.moduleCat_exact_iff_ker_sub_range _).mp (exact₂ hS n))

/-! ### Connecting maps -/

/-- If $`\hat{H}^n(G, X_2) = 0` and $`\hat{H}^{n+1}(G, X_2) = 0`, the connecting map
$`\hat{H}^n(G, X_3) \longrightarrow \hat{H}^{n+1}(G, X_1)` is bijective. -/
theorem δ_bijective_of_isZero_X₂ (n : ℤ) (h₀ : IsZero (tateCohomology S.X₂ n))
    (h₁ : IsZero (tateCohomology S.X₂ (n + 1))) :
    Function.Bijective (δ hS n) :=
  ConcreteCategory.bijective_of_isIso
    ((map_tateComplexFunctor_shortExact hS).δIso n (n + 1) rfl h₀ h₁).hom

end ShortExact

/-- *Isomorphisms transported along connecting maps.* For a morphism $`\Phi : A \longrightarrow B`
of short exact sequences of representations whose connecting maps in degree {lean}`n` are
isomorphisms and which induces an isomorphism on the third terms in degree {lean}`n`, the induced
map on the first terms is an isomorphism in degree $`n + 1`. -/
theorem isIso_map_τ₁_of_isIso_δ {A B : ShortComplex (Rep k G)} (hA : A.ShortExact)
    (hB : B.ShortExact) (Φ : A ⟶ B) (n : ℤ) [IsIso (δ hA n)]
    [IsIso (δ hB n)] [IsIso ((tateCohomologyFunctor n).map Φ.τ₃)] :
    IsIso ((tateCohomologyFunctor (n + 1)).map Φ.τ₁) := by
  have : IsIso (δ hA n ≫ (tateCohomologyFunctor (n + 1)).map Φ.τ₁) := by
    rw [δ_naturality hA hB Φ n]
    infer_instance
  exact IsIso.of_isIso_comp_left (δ hA n) _

/-- *The connecting maps of a $`3 \times 3` diagram anticommute in Tate cohomology.* Let {lean}`D`
be a $`3 \times 3` diagram of representations, presented as a short complex {lean}`D.X₁`
$`\longrightarrow` {lean}`D.X₂` $`\longrightarrow` {lean}`D.X₃` of short complexes, with short exact
rows and short exact outer columns. Then the two composites of connecting maps
$`\hat{H}^n(G, X_{33}) \longrightarrow \hat{H}^{n+2}(G, X_{11})`, through the third row and the
first column, and through the third column and the first row, differ by a sign. -/
theorem δ_comp_δ_eq_neg (D : ShortComplex (ShortComplex (Rep k G)))
    (h₁ : D.X₁.ShortExact) (h₂ : D.X₂.ShortExact) (h₃ : D.X₃.ShortExact)
    (h₁' : (D.map ShortComplex.π₁).ShortExact)
    (h₃' : (D.map ShortComplex.π₃).ShortExact) (n : ℤ) :
    δ h₃ n ≫ δ h₁' (n + 1) = -(δ h₃' n ≫ δ h₁ (n + 1)) := by
  -- The image of `D` under the Tate complex functor, a `3 × 3` diagram of cochain complexes.
  let F := (tateComplexFunctor k G).mapShortComplex
  let D' := ShortComplex.mk (F.map D.f) (F.map D.g) (by
    rw [← F.map_comp, D.zero]
    apply ShortComplex.hom_ext <;> exact (tateComplexFunctor k G).map_zero _ _)
  -- The Tate connecting maps are the homology connecting maps of the rows and columns of D'.
  exact HomologicalComplex.HomologySequence.δ_comp_δ_eq_neg D'
    (map_tateComplexFunctor_shortExact h₁) (map_tateComplexFunctor_shortExact h₂)
    (map_tateComplexFunctor_shortExact h₃) (map_tateComplexFunctor_shortExact h₁')
    (map_tateComplexFunctor_shortExact h₃') n (n + 1) (n + 1 + 1) rfl rfl

end TauCeti.TateCohomology
